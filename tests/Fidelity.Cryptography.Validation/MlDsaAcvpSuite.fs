module Fidelity.Cryptography.Validation.MlDsaAcvpSuite

open System
open System.Diagnostics
open System.IO
open System.Security.Cryptography
open System.Text
open System.Text.Json
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (stdinText: string option) (timeoutMs: int) : Result<FsiRunResult, string> =
    let psi = ProcessStartInfo()
    psi.FileName <- fileName
    psi.WorkingDirectory <- workingDir
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.RedirectStandardInput <- stdinText.IsSome
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    for a in args do
        psi.ArgumentList.Add(a)

    use proc = new Process(StartInfo = psi)
    if not (proc.Start()) then
        Error $"Failed to start process '{fileName}'."
    else
        let stdoutTask = proc.StandardOutput.ReadToEndAsync()
        let stderrTask = proc.StandardError.ReadToEndAsync()
        match stdinText with
        | Some payload ->
            proc.StandardInput.Write(payload)
            proc.StandardInput.Close()
        | None -> ()
        let exited = proc.WaitForExit(timeoutMs)
        if not exited then
            try proc.Kill(entireProcessTree = true) with _ -> ()
            let _ = proc.WaitForExit(5000)
            Ok {
                ExitCode = -1
                StdOut = (try stdoutTask.GetAwaiter().GetResult() with _ -> "")
                StdErr = (try stderrTask.GetAwaiter().GetResult() with _ -> "")
                TimedOut = true
            }
        else
            Ok {
                ExitCode = proc.ExitCode
                StdOut = stdoutTask.GetAwaiter().GetResult()
                StdErr = stderrTask.GetAwaiter().GetResult()
                TimedOut = false
            }

let private evalNativeSpecs (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let results = ResizeArray<string>(specs.Length)
    let rec loop (remaining: string list) =
        match remaining with
        | [] -> Ok (results.ToArray())
        | _ ->
            let chunk = ResizeArray<string>()
            let mutable charBudget = 0
            let mutable rest = remaining
            while not (List.isEmpty rest) && chunk.Count < 16 && (chunk.Count = 0 || charBudget + rest.Head.Length + 16 < 55000) do
                let s = rest.Head
                chunk.Add(s)
                charBudget <- charBudget + s.Length + 16
                rest <- rest.Tail
            let args = "--eval-many" :: (Seq.toList chunk)
            match runProcess binaryPath repoRoot args None 180_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "MlDsaTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 ->
                Error $"MlDsaTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}"
            | Ok r ->
                let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Count then
                    Error $"MlDsaTests --eval-many returned {lines.Length} lines for {chunk.Count} specs."
                else
                    for line in lines do
                        results.Add(line.Trim().ToLowerInvariant())
                    loop rest
    loop specs

let private preHashOidHex (hashAlg: string) : string =
    match hashAlg with
    | "SHA2-256" -> "0609608648016503040201"
    | "SHA2-384" -> "0609608648016503040202"
    | "SHA2-512" -> "0609608648016503040203"
    | "SHA2-224" -> "0609608648016503040204"
    | "SHA2-512/224" -> "0609608648016503040205"
    | "SHA2-512/256" -> "0609608648016503040206"
    | "SHA3-224" -> "0609608648016503040207"
    | "SHA3-256" -> "0609608648016503040208"
    | "SHA3-384" -> "0609608648016503040209"
    | "SHA3-512" -> "060960864801650304020a"
    | "SHAKE-128" -> "060960864801650304020b"
    | "SHAKE-256" -> "060960864801650304020c"
    | other -> failwith $"Unsupported FIPS 204 preHash algorithm '{other}'"

let private nativePreHashAlgOpt (pCode: string) (hashAlg: string) : string option =
    match pCode, hashAlg with
    | "44", "SHA2-256" -> Some "sha256"
    | "44", "SHA3-256" -> Some "sha3-256"
    | "44", "SHAKE-128" -> Some "shake128"
    | _, "SHA3-512" -> Some "sha3-512"
    | _, "SHAKE-256" -> Some "shake256"
    | _ -> None

// Compute FIPS 204 pre-hash digests in batch via Node's crypto module for ACVP preHash test vectors.
let private computePreHashDigestsBatch (repoRoot: string) (requests: (string * string) list) : Result<string array, string> =
    if List.isEmpty requests then Ok [||]
    else
        let sb = StringBuilder()
        for (alg, msgHex) in requests do
            sb.Append(alg).Append(':').Append(msgHex).Append('\n') |> ignore
        let js = """
import fs from 'node:fs';
import crypto from 'node:crypto';
const map = {
  'SHA2-224': ['sha224', undefined],
  'SHA2-256': ['sha256', undefined],
  'SHA2-384': ['sha384', undefined],
  'SHA2-512': ['sha512', undefined],
  'SHA2-512/224': ['sha512-224', undefined],
  'SHA2-512/256': ['sha512-256', undefined],
  'SHA3-224': ['sha3-224', undefined],
  'SHA3-256': ['sha3-256', undefined],
  'SHA3-384': ['sha3-384', undefined],
  'SHA3-512': ['sha3-512', undefined],
  'SHAKE-128': ['shake128', 32],
  'SHAKE-256': ['shake256', 64],
};
const input = fs.readFileSync(0, 'utf8').trim();
const lines = input.length === 0 ? [] : input.split('\n');
const out = [];
for (const line of lines) {
  const idx = line.indexOf(':');
  const alg = line.slice(0, idx);
  const msg = Buffer.from(line.slice(idx + 1), 'hex');
  const [name, outLen] = map[alg];
  const h = outLen ? crypto.createHash(name, { outputLength: outLen }) : crypto.createHash(name);
  h.update(msg);
  out.push(h.digest('hex'));
}
process.stdout.write(out.join('\n') + '\n');
"""
        match runProcess "node" repoRoot [ "--input-type=module"; "-e"; js ] (Some (sb.ToString())) 60_000 with
        | Error err -> Error err
        | Ok r when r.TimedOut -> Error "Node pre-hash digest helper timed out."
        | Ok r when r.ExitCode <> 0 -> Error $"Node pre-hash digest helper failed (exit {r.ExitCode}): {r.StdErr}"
        | Ok r ->
            let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
            if lines.Length <> requests.Length then
                Error $"Node pre-hash helper returned {lines.Length} lines for {requests.Length} requests."
            else
                Ok (lines |> Array.map (fun l -> l.Trim().ToLowerInvariant()))

let private evalNobleMlDsa
    (nobleMlDsaPath: string)
    (nobleSha3Path: string)
    (nobleHashUtilsPath: string)
    (repoRoot: string)
    (specs: string list) : Result<string array, string> =
    let sb = StringBuilder()
    for s in specs do
        sb.Append(s).Append('\n') |> ignore

    let mlDsaUri = Uri(nobleMlDsaPath).AbsoluteUri
    let sha3Uri = Uri(nobleSha3Path).AbsoluteUri
    let hashUtilsUri = Uri(nobleHashUtilsPath).AbsoluteUri

    let jsDriver = $"""
import fs from 'node:fs';
import module from 'node:module';

module.registerHooks({{
  resolve(specifier, context, nextResolve) {{
    if (specifier === '@noble/hashes/sha3.js') return {{ url: '{sha3Uri}', shortCircuit: true }};
    if (specifier === '@noble/hashes/utils.js') return {{ url: '{hashUtilsUri}', shortCircuit: true }};
    return nextResolve(specifier, context);
  }}
}});

const {{ ml_dsa44, ml_dsa65, ml_dsa87, __tests }} = await import('{mlDsaUri}');
const {{ sha3_256, sha3_512, shake128, shake256 }} = await import('{sha3Uri}');
const {{ bytesToHex, hexToBytes }} = await import('{hashUtilsUri}');

const Q = 8380417;
function canon(v) {{
  let r = v %% Q;
  return r < 0 ? r + Q : r;
}}
function dsaOf(p) {{
  if (p === '44') return ml_dsa44;
  if (p === '65') return ml_dsa65;
  if (p === '87') return ml_dsa87;
  throw new Error('Unknown ML-DSA param ' + p);
}}
function hashOf(name) {{
  if (name === 'sha3-256') return sha3_256;
  if (name === 'sha3-512') return sha3_512;
  if (name === 'shake128') {{
    const fn = Object.assign((m) => shake128(m, {{ dkLen: 32 }}), {{
      outputLen: 32,
      blockLen: shake128.blockLen,
      oid: shake128.oid,
      create: () => shake128.create({{ dkLen: 32 }})
    }});
    return fn;
  }}
  if (name === 'shake256') {{
    const fn = Object.assign((m) => shake256(m, {{ dkLen: 64 }}), {{
      outputLen: 64,
      blockLen: shake256.blockLen,
      oid: shake256.oid,
      create: () => shake256.create({{ dkLen: 64 }})
    }});
    return fn;
  }}
  throw new Error('Unknown hash ' + name);
}}
function i32LeHexToPoly(hex) {{
  const b = hexToBytes(hex);
  const dv = new DataView(b.buffer, b.byteOffset, b.byteLength);
  const out = new Int32Array(256);
  for (let i = 0; i < 256; i++) out[i] = dv.getInt32(i * 4, true);
  return out;
}}
function polyToI32LeHex(p, canonicalize) {{
  const b = new Uint8Array(1024);
  const dv = new DataView(b.buffer);
  for (let i = 0; i < 256; i++) dv.setInt32(i * 4, canonicalize ? canon(p[i]) : p[i], true);
  return bytesToHex(b);
}}
const round88 = __tests.getRounding(95232);
const round32 = __tests.getRounding(261888);

const input = fs.readFileSync(0, 'utf8').trim();
const lines = input.length === 0 ? [] : input.split('\n');
const out = [];
for (const line of lines) {{
  const parts = line.split(':');
  const op = parts[0];
  if (op === 'kg') {{
    const kp = dsaOf(parts[1]).keygen(hexToBytes(parts[2]));
    out.push(bytesToHex(kp.publicKey) + ':' + bytesToHex(kp.secretKey));
  }} else if (op === 'getpk') {{
    out.push(bytesToHex(dsaOf(parts[1]).getPublicKey(hexToBytes(parts[2]))));
  }} else if (op === 'sign-pure') {{
    const sig = dsaOf(parts[1]).sign(hexToBytes(parts[3]), hexToBytes(parts[2]), {{
      context: hexToBytes(parts[4]),
      extraEntropy: hexToBytes(parts[5]),
    }});
    out.push(bytesToHex(sig));
  }} else if (op === 'ver-pure') {{
    const ok = dsaOf(parts[1]).verify(hexToBytes(parts[5]), hexToBytes(parts[3]), hexToBytes(parts[2]), {{
      context: hexToBytes(parts[4]),
    }});
    out.push(ok ? '1' : '0');
  }} else if (op === 'sign-mu') {{
    const sig = dsaOf(parts[1]).internal.sign(hexToBytes(parts[3]), hexToBytes(parts[2]), {{
      externalMu: true,
      extraEntropy: hexToBytes(parts[4]),
    }});
    out.push(bytesToHex(sig));
  }} else if (op === 'ver-mu') {{
    const ok = dsaOf(parts[1]).internal.verify(hexToBytes(parts[4]), hexToBytes(parts[3]), hexToBytes(parts[2]), {{
      externalMu: true,
    }});
    out.push(ok ? '1' : '0');
  }} else if (op === 'sign-ph-native') {{
    const ph = dsaOf(parts[1]).prehash(hashOf(parts[2]));
    const sig = ph.sign(hexToBytes(parts[4]), hexToBytes(parts[3]), {{
      context: hexToBytes(parts[5]),
      extraEntropy: hexToBytes(parts[6]),
    }});
    out.push(bytesToHex(sig));
  }} else if (op === 'ver-ph-native') {{
    const ph = dsaOf(parts[1]).prehash(hashOf(parts[2]));
    const ok = ph.verify(hexToBytes(parts[6]), hexToBytes(parts[4]), hexToBytes(parts[3]), {{
      context: hexToBytes(parts[5]),
    }});
    out.push(ok ? '1' : '0');
  }} else if (op === 'ring-ntt') {{
    const p = i32LeHexToPoly(parts[1]);
    __tests.nttForward(p, 0);
    out.push(polyToI32LeHex(p, true));
  }} else if (op === 'ring-intt') {{
    const p = i32LeHexToPoly(parts[1]);
    __tests.nttInverse(p, 0);
    out.push(polyToI32LeHex(p, true));
  }} else if (op === 'ring-mul') {{
    const a = i32LeHexToPoly(parts[1]);
    const b = i32LeHexToPoly(parts[2]);
    const dst = new Int32Array(256);
    __tests.mulNTTInto(dst, a, 0, b);
    out.push(polyToI32LeHex(dst, true));
  }} else if (op === 'ring-p2r') {{
    const t = i32LeHexToPoly(parts[1]);
    const s2 = i32LeHexToPoly(parts[2]);
    const t1 = new Int32Array(256);
    const t0 = new Int32Array(256);
    __tests.power2RoundInto(t1, t0, t, s2, 0);
    out.push(polyToI32LeHex(t1, false) + ':' + polyToI32LeHex(t0, false));
  }} else if (op === 'ring-hb') {{
    const is32 = parts[1] === '32';
    const w = i32LeHexToPoly(parts[2]);
    const w1 = new Uint8Array(256);
    const packed = new Uint8Array(is32 ? 128 : 192);
    (is32 ? round32 : round88).highBitsAndPackW1(w, 0, w1, packed, 0);
    const w1i = new Int32Array(256);
    for (let i = 0; i < 256; i++) w1i[i] = w1[i];
    out.push(polyToI32LeHex(w1i, false) + ':' + bytesToHex(packed));
  }} else if (op === 'ring-lb') {{
    const is32 = parts[1] === '32';
    const w = i32LeHexToPoly(parts[2]);
    const cs2 = i32LeHexToPoly(parts[3]);
    const r0 = new Int32Array(256);
    (is32 ? round32 : round88).lowBitsSub(r0, 0, w, cs2);
    out.push(polyToI32LeHex(r0, false));
  }} else if (op === 'ring-uh') {{
    const is32 = parts[1] === '32';
    const w = i32LeHexToPoly(parts[2]);
    const h = hexToBytes(parts[3]);
    const packed = new Uint8Array(is32 ? 128 : 192);
    (is32 ? round32 : round88).useHintAndPackW1(w, h, packed, 0);
    out.push(bytesToHex(packed));
  }} else if (op === 'ring-expa') {{
    const rho = hexToBytes(parts[1]);
    const jCol = parseInt(parts[2], 10);
    const iRow = parseInt(parts[3], 10);
    const seed = new Uint8Array(34);
    seed.set(rho, 0); seed[32] = jCol; seed[33] = iRow;
    const xof = shake128.create({{}});
    xof.update(seed);
    const p = new Int32Array(256);
    let cnt = 0;
    while (cnt < 256) {{
      const blk = xof.xof(168);
      for (let off = 0; off < 168 && cnt < 256; off += 3) {{
        const t = (blk[off] | (blk[off + 1] << 8) | (blk[off + 2] << 16)) & 0x7fffff;
        if (t < Q) p[cnt++] = t;
      }}
    }}
    out.push(polyToI32LeHex(p, false));
  }} else if (op === 'ring-exps') {{
    const eta = parseInt(parts[1], 10);
    const rhoP = hexToBytes(parts[2]);
    const nonce = parseInt(parts[3], 10);
    const seed = new Uint8Array(66);
    seed.set(rhoP, 0); seed[64] = nonce & 0xff; seed[65] = (nonce >> 8) & 0xff;
    const xof = shake256.create({{}});
    xof.update(seed);
    const p = new Int32Array(256);
    let cnt = 0;
    while (cnt < 256) {{
      const blk = xof.xof(136);
      for (let off = 0; off < 136 && cnt < 256; off++) {{
        const b = blk[off];
        const t0 = b & 0xf, t1 = b >> 4;
        if (eta === 2) {{
          if (t0 < 15) p[cnt++] = 2 - (t0 %% 5);
          if (t1 < 15 && cnt < 256) p[cnt++] = 2 - (t1 %% 5);
        }} else {{
          if (t0 < 9) p[cnt++] = 4 - t0;
          if (t1 < 9 && cnt < 256) p[cnt++] = 4 - t1;
        }}
      }}
    }}
    out.push(polyToI32LeHex(p, false));
  }} else if (op === 'ring-expm') {{
    const g1 = parseInt(parts[1], 10);
    const rhoP = hexToBytes(parts[2]);
    const kappa = parseInt(parts[3], 10);
    const seed = new Uint8Array(66);
    seed.set(rhoP, 0); seed[64] = kappa & 0xff; seed[65] = (kappa >> 8) & 0xff;
    const dkLen = g1 === 131072 ? 576 : 640;
    const buf = shake256(seed, {{ dkLen }});
    const p = new Int32Array(256);
    if (g1 === 131072) {{
      for (let i = 0; i < 64; i++) {{
        const o = i * 9;
        p[i * 4]     = g1 - (buf[o] | (buf[o + 1] << 8) | ((buf[o + 2] & 3) << 16));
        p[i * 4 + 1] = g1 - ((buf[o + 2] >> 2) | (buf[o + 3] << 6) | ((buf[o + 4] & 15) << 14));
        p[i * 4 + 2] = g1 - ((buf[o + 4] >> 4) | (buf[o + 5] << 4) | ((buf[o + 6] & 63) << 12));
        p[i * 4 + 3] = g1 - ((buf[o + 6] >> 6) | (buf[o + 7] << 2) | (buf[o + 8] << 10));
      }}
    }} else {{
      for (let i = 0; i < 128; i++) {{
        const o = i * 5;
        p[i * 2]     = g1 - (buf[o] | (buf[o + 1] << 8) | ((buf[o + 2] & 15) << 16));
        p[i * 2 + 1] = g1 - ((buf[o + 2] >> 4) | (buf[o + 3] << 4) | (buf[o + 4] << 12));
      }}
    }}
    out.push(polyToI32LeHex(p, false));
  }} else if (op === 'ring-sib') {{
    const tau = parseInt(parts[1], 10);
    const seed = hexToBytes(parts[2]);
    const xof = shake256.create({{}});
    xof.update(seed);
    let blk = xof.xof(136);
    let signs = 0n;
    for (let i = 0; i < 8; i++) signs |= BigInt(blk[i]) << BigInt(i * 8);
    let pos = 8;
    const p = new Int32Array(256);
    for (let i = 256 - tau; i < 256; i++) {{
      let b = 256;
      while (b > i) {{
        if (pos >= 136) {{ blk = xof.xof(136); pos = 0; }}
        b = blk[pos++];
      }}
      p[i] = p[b];
      p[b] = 1 - 2 * Number(signs & 1n);
      signs >>= 1n;
    }}
    out.push(polyToI32LeHex(p, false));
  }} else if (op === 'ring-codec-t1') {{
    const p = i32LeHexToPoly(parts[1]);
    const buf = new Uint8Array(320);
    for (let i = 0; i < 64; i++) {{
      const j = i * 4, o = i * 5;
      buf[o] = p[j] & 255;
      buf[o + 1] = ((p[j] >> 8) | (p[j + 1] << 2)) & 255;
      buf[o + 2] = ((p[j + 1] >> 6) | (p[j + 2] << 4)) & 255;
      buf[o + 3] = ((p[j + 2] >> 4) | (p[j + 3] << 6)) & 255;
      buf[o + 4] = (p[j + 3] >> 2) & 255;
    }}
    out.push(bytesToHex(buf));
  }} else if (op === 'ring-codec-t0') {{
    const p = i32LeHexToPoly(parts[1]);
    const buf = new Uint8Array(416);
    for (let i = 0; i < 32; i++) {{
      const t = [];
      for (let k = 0; k < 8; k++) t.push(4096 - p[i * 8 + k]);
      const o = i * 13;
      buf[o] = t[0] & 255;
      buf[o + 1] = ((t[0] >> 8) | (t[1] << 5)) & 255;
      buf[o + 2] = (t[1] >> 3) & 255;
      buf[o + 3] = ((t[1] >> 11) | (t[2] << 2)) & 255;
      buf[o + 4] = ((t[2] >> 6) | (t[3] << 7)) & 255;
      buf[o + 5] = (t[3] >> 1) & 255;
      buf[o + 6] = ((t[3] >> 9) | (t[4] << 4)) & 255;
      buf[o + 7] = (t[4] >> 4) & 255;
      buf[o + 8] = ((t[4] >> 12) | (t[5] << 1)) & 255;
      buf[o + 9] = ((t[5] >> 7) | (t[6] << 6)) & 255;
      buf[o + 10] = (t[6] >> 2) & 255;
      buf[o + 11] = ((t[6] >> 10) | (t[7] << 3)) & 255;
      buf[o + 12] = (t[7] >> 5) & 255;
    }}
    out.push(bytesToHex(buf));
  }} else if (op === 'ring-codec-eta') {{
    const eta = parseInt(parts[1], 10);
    const p = i32LeHexToPoly(parts[2]);
    if (eta === 2) {{
      const buf = new Uint8Array(96);
      for (let i = 0; i < 32; i++) {{
        const t = [];
        for (let k = 0; k < 8; k++) t.push(2 - p[i * 8 + k]);
        const o = i * 3;
        buf[o] = (t[0] | (t[1] << 3) | (t[2] << 6)) & 255;
        buf[o + 1] = ((t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7)) & 255;
        buf[o + 2] = ((t[5] >> 1) | (t[6] << 2) | (t[7] << 5)) & 255;
      }}
      out.push(bytesToHex(buf));
    }} else {{
      const buf = new Uint8Array(128);
      for (let i = 0; i < 128; i++) {{
        buf[i] = ((4 - p[i * 2]) | ((4 - p[i * 2 + 1]) << 4)) & 255;
      }}
      out.push(bytesToHex(buf));
    }}
  }} else if (op === 'ring-codec-z') {{
    const g1 = parseInt(parts[1], 10);
    const p = i32LeHexToPoly(parts[2]);
    if (g1 === 131072) {{
      const buf = new Uint8Array(576);
      for (let i = 0; i < 64; i++) {{
        const t0 = g1 - p[i * 4], t1 = g1 - p[i * 4 + 1], t2 = g1 - p[i * 4 + 2], t3 = g1 - p[i * 4 + 3];
        const o = i * 9;
        buf[o] = t0 & 255; buf[o + 1] = (t0 >> 8) & 255; buf[o + 2] = ((t0 >> 16) | (t1 << 2)) & 255;
        buf[o + 3] = (t1 >> 6) & 255; buf[o + 4] = ((t1 >> 14) | (t2 << 4)) & 255; buf[o + 5] = (t2 >> 4) & 255;
        buf[o + 6] = ((t2 >> 12) | (t3 << 6)) & 255; buf[o + 7] = (t3 >> 2) & 255; buf[o + 8] = (t3 >> 10) & 255;
      }}
      out.push(bytesToHex(buf));
    }} else {{
      const buf = new Uint8Array(640);
      for (let i = 0; i < 128; i++) {{
        const t0 = g1 - p[i * 2], t1 = g1 - p[i * 2 + 1];
        const o = i * 5;
        buf[o] = t0 & 255; buf[o + 1] = (t0 >> 8) & 255; buf[o + 2] = ((t0 >> 16) | (t1 << 4)) & 255;
        buf[o + 3] = (t1 >> 4) & 255; buf[o + 4] = (t1 >> 12) & 255;
      }}
      out.push(bytesToHex(buf));
    }}
  }} else if (op === 'ring-codec-hint') {{
    const k = parseInt(parts[1], 10);
    const omega = parseInt(parts[2], 10);
    const bits = hexToBytes(parts[3]);
    const buf = new Uint8Array(omega + k);
    let idx = 0;
    for (let i = 0; i < k; i++) {{
      for (let j = 0; j < 256; j++) {{
        if (bits[i * 256 + j] !== 0) buf[idx++] = j;
      }}
      buf[omega + i] = idx;
    }}
    out.push(bytesToHex(buf));
  }} else if (op === 'ring-mkhint') {{
    const gamma2 = parts[1] === '32' ? 261888 : 95232;
    const r0 = i32LeHexToPoly(parts[2]);
    const ct0 = i32LeHexToPoly(parts[3]);
    const w1 = i32LeHexToPoly(parts[4]);
    const bits = new Uint8Array(256);
    for (let i = 0; i < 256; i++) {{
      const zSigned = (r0[i] + ct0[i]) | 0;
      bits[i] = (zSigned > gamma2 || zSigned < -gamma2 || (zSigned === -gamma2 && w1[i] !== 0)) ? 1 : 0;
    }}
    out.push(bytesToHex(bits));
  }} else {{
    throw new Error('Unknown op: ' + op);
  }}
}}
process.stdout.write(out.join('\n') + '\n');
"""
    match runProcess "node" repoRoot [ "--input-type=module"; "-e"; jsDriver ] (Some (sb.ToString())) 120_000 with
    | Error err -> Error err
    | Ok r when r.TimedOut -> Error "Node @noble/post-quantum ML-DSA oracle timed out."
    | Ok r when r.ExitCode <> 0 ->
        Error $"Node @noble/post-quantum ML-DSA oracle failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
        if lines.Length <> specs.Length then
            Error $"Node @noble/post-quantum returned {lines.Length} lines for {specs.Length} specs."
        else
            Ok (lines |> Array.map (fun l -> l.Trim().ToLowerInvariant()))

let private paramCodeOf (ps: string) : string =
    match ps with
    | "ML-DSA-44" -> "44"
    | "ML-DSA-65" -> "65"
    | "ML-DSA-87" -> "87"
    | other -> failwith $"Unexpected ML-DSA parameterSet '{other}'"

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private polyToI32LeHex (coeffs: int array) : string =
    let bytes = Array.zeroCreate<byte> 1024
    for i = 0 to 255 do
        let v = coeffs.[i]
        bytes.[i * 4] <- byte (v &&& 0xff)
        bytes.[i * 4 + 1] <- byte ((v >>> 8) &&& 0xff)
        bytes.[i * 4 + 2] <- byte ((v >>> 16) &&& 0xff)
        bytes.[i * 4 + 3] <- byte ((v >>> 24) &&& 0xff)
    bytesToHex bytes

let private reqStr (el: JsonElement) (prop: string) : string =
    match el.GetProperty(prop).GetString() with
    | null -> failwith $"Missing required string property '{prop}' in ACVP JSON."
    | s -> s

let private reqHex (el: JsonElement) (prop: string) : string =
    (reqStr el prop).ToLowerInvariant()

let private optHex (el: JsonElement) (prop: string) : string =
    match el.TryGetProperty(prop) with
    | true, v when v.ValueKind = JsonValueKind.String ->
        match v.GetString() with
        | null -> ""
        | s -> s.ToLowerInvariant()
    | _ -> ""

let private loadAcvpKeyGenSpecs (acvpDir: string) : (string * string * string) list =
    let promptPath = Path.Combine(acvpDir, "ML-DSA-keyGen-FIPS204/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "ML-DSA-keyGen-FIPS204/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string * string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- (reqHex t "pk", reqHex t "sk")
    let cases = ResizeArray<string * string * string>()
    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let seedHex = reqHex t "seed"
            let (pk, sk) = expectedMap.[tcId]
            cases.Add($"ACVP-keyGen-{ps}-tc{tcId}", $"kg:{pCode}:{seedHex}", $"{pk}:{sk}")
    Seq.toList cases

let private loadAcvpSigGenSpecs (repoRoot: string) (acvpDir: string) : Result<(string * string * string) list * (string * string * string) list, string> =
    let promptPath = Path.Combine(acvpDir, "ML-DSA-sigGen-FIPS204/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "ML-DSA-sigGen-FIPS204/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- reqHex t "signature"

    let preHashReqs = ResizeArray<string * string>()
    let preHashMeta = ResizeArray<string * string * int * string * string * string * string * string * string>()
    let directCases = ResizeArray<string * string * string>()
    let nativePreHashExtra = ResizeArray<string * string * string>()
    let zeroRnd = String.replicate 64 "0"

    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        let det = tg.GetProperty("deterministic").GetBoolean()
        let iface = reqStr tg "signatureInterface"
        let preHashMode =
            match tg.TryGetProperty("preHash") with
            | true, v -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        let extMu =
            match tg.TryGetProperty("externalMu") with
            | true, v -> v.GetBoolean()
            | _ -> false

        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let sk = reqHex t "sk"
            let rnd = if det then zeroRnd else reqHex t "rnd"
            let expSig = expectedMap.[tcId]
            if iface = "internal" then
                if extMu then
                    let mu = reqHex t "mu"
                    directCases.Add($"ACVP-sigGen-extMu-{ps}-tc{tcId}", $"sign-mu:{pCode}:{sk}:{mu}:{rnd}", expSig)
                else
                    let msg = reqHex t "message"
                    directCases.Add($"ACVP-sigGen-int-{ps}-tc{tcId}", $"sign-int:{pCode}:{sk}:{msg}:{rnd}", expSig)
            elif preHashMode = "pure" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                directCases.Add($"ACVP-sigGen-pure-{ps}-tc{tcId}", $"sign-pure:{pCode}:{sk}:{msg}:{ctx}:{rnd}", expSig)
            elif preHashMode = "preHash" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                let hashAlg = reqStr t "hashAlg"
                preHashReqs.Add((hashAlg, msg))
                preHashMeta.Add((ps, pCode, tcId, hashAlg, sk, msg, ctx, rnd, expSig))
                match nativePreHashAlgOpt pCode hashAlg with
                | Some natAlg ->
                    nativePreHashExtra.Add($"ACVP-sigGen-nativePH-{ps}-{hashAlg}-tc{tcId}", $"sign-ph-native:{pCode}:{natAlg}:{sk}:{msg}:{ctx}:{rnd}", expSig)
                | None -> ()
            else
                failwith $"Unexpected ACVP sigGen group interface={iface} preHash={preHashMode}"

    match computePreHashDigestsBatch repoRoot (Seq.toList preHashReqs) with
    | Error err -> Error err
    | Ok digests ->
        for idx = 0 to preHashMeta.Count - 1 do
            let (ps, pCode, tcId, hashAlg, sk, _msg, ctx, rnd, expSig) = preHashMeta.[idx]
            let oidHex = preHashOidHex hashAlg
            directCases.Add($"ACVP-sigGen-preHash-{ps}-{hashAlg}-tc{tcId}", $"sign-ph-dig:{pCode}:{oidHex}:{digests.[idx]}:{sk}:{ctx}:{rnd}", expSig)
        Ok (Seq.toList directCases, Seq.toList nativePreHashExtra)

let private loadAcvpSigVerSpecs (repoRoot: string) (acvpDir: string) : Result<(string * string * string) list * (string * string * string) list, string> =
    let promptPath = Path.Combine(acvpDir, "ML-DSA-sigVer-FIPS204/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "ML-DSA-sigVer-FIPS204/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- if t.GetProperty("testPassed").GetBoolean() then "1" else "0"

    let preHashReqs = ResizeArray<string * string>()
    let preHashMeta = ResizeArray<string * string * int * string * string * string * string * string * string>()
    let directCases = ResizeArray<string * string * string>()
    let nativePreHashExtra = ResizeArray<string * string * string>()

    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        let iface = reqStr tg "signatureInterface"
        let preHashMode =
            match tg.TryGetProperty("preHash") with
            | true, v -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        let extMu =
            match tg.TryGetProperty("externalMu") with
            | true, v -> v.GetBoolean()
            | _ -> false

        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let pk = reqHex t "pk"
            let sigHex = reqHex t "signature"
            let expPass = expectedMap.[tcId]
            if iface = "internal" then
                if extMu then
                    let mu = reqHex t "mu"
                    directCases.Add($"ACVP-sigVer-extMu-{ps}-tc{tcId}", $"ver-mu:{pCode}:{pk}:{mu}:{sigHex}", expPass)
                else
                    let msg = reqHex t "message"
                    directCases.Add($"ACVP-sigVer-int-{ps}-tc{tcId}", $"ver-int:{pCode}:{pk}:{msg}:{sigHex}", expPass)
            elif preHashMode = "pure" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                directCases.Add($"ACVP-sigVer-pure-{ps}-tc{tcId}", $"ver-pure:{pCode}:{pk}:{msg}:{ctx}:{sigHex}", expPass)
            elif preHashMode = "preHash" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                let hashAlg = reqStr t "hashAlg"
                preHashReqs.Add((hashAlg, msg))
                preHashMeta.Add((ps, pCode, tcId, hashAlg, pk, msg, ctx, sigHex, expPass))
                match nativePreHashAlgOpt pCode hashAlg with
                | Some natAlg ->
                    nativePreHashExtra.Add($"ACVP-sigVer-nativePH-{ps}-{hashAlg}-tc{tcId}", $"ver-ph-native:{pCode}:{natAlg}:{pk}:{msg}:{ctx}:{sigHex}", expPass)
                | None -> ()
            else
                failwith $"Unexpected ACVP sigVer group interface={iface} preHash={preHashMode}"

    match computePreHashDigestsBatch repoRoot (Seq.toList preHashReqs) with
    | Error err -> Error err
    | Ok digests ->
        for idx = 0 to preHashMeta.Count - 1 do
            let (ps, pCode, tcId, hashAlg, pk, _msg, ctx, sigHex, expPass) = preHashMeta.[idx]
            let oidHex = preHashOidHex hashAlg
            directCases.Add($"ACVP-sigVer-preHash-{ps}-{hashAlg}-tc{tcId}", $"ver-ph-dig:{pCode}:{oidHex}:{digests.[idx]}:{pk}:{ctx}:{sigHex}", expPass)
        Ok (Seq.toList directCases, Seq.toList nativePreHashExtra)

let private buildRingDifferentialSpecs () : (string * string) list =
    let rng = Random(20260204)
    let Q = 8380417
    let specs = ResizeArray<string * string>()

    let randomCanonPoly () = Array.init 256 (fun _ -> rng.Next(0, Q))
    let edgePolys = [
        ("all-zero", Array.zeroCreate<int> 256)
        ("all-one", Array.create 256 1)
        ("all-q-minus-1", Array.create 256 (Q - 1))
        ("alt-0-q-1", Array.init 256 (fun i -> if i % 2 = 0 then 0 else Q - 1))
        ("impulse-0", Array.init 256 (fun i -> if i = 0 then 1 else 0))
        ("impulse-255", Array.init 256 (fun i -> if i = 255 then Q - 1 else 0))
    ]

    // 1. NTT and INTT on edge + 12 seeded polynomials
    for (name, p) in edgePolys do
        let h = polyToI32LeHex p
        specs.Add($"ring-ntt-{name}", $"ring-ntt:{h}")
        specs.Add($"ring-intt-{name}", $"ring-intt:{h}")
    for i = 0 to 11 do
        let h = polyToI32LeHex (randomCanonPoly ())
        specs.Add($"ring-ntt-rand-{i}", $"ring-ntt:{h}")
        specs.Add($"ring-intt-rand-{i}", $"ring-intt:{h}")

    // 2. Pointwise NTT multiply on edge + 12 seeded pairs
    for (name, p) in edgePolys do
        specs.Add($"ring-mul-{name}", $"ring-mul:{polyToI32LeHex p}:{polyToI32LeHex (randomCanonPoly ())}")
    for i = 0 to 11 do
        specs.Add($"ring-mul-rand-{i}", $"ring-mul:{polyToI32LeHex (randomCanonPoly ())}:{polyToI32LeHex (randomCanonPoly ())}")

    // 3. Power2Round boundary + seeded polynomials
    let p2rEdgeT = Array.init 256 (fun i ->
        match i with
        | 0 -> 0 | 1 -> 1 | 2 -> 4095 | 3 -> 4096 | 4 -> 4097
        | 5 -> Q - 1 | 6 -> Q - 2 | 7 -> Q - 4096 | 8 -> Q - 4097
        | _ -> (i * 32767) % Q)
    let p2rEdgeS2 = Array.init 256 (fun i -> (i % 9) - 4)
    specs.Add("ring-p2r-edge", $"ring-p2r:{polyToI32LeHex p2rEdgeT}:{polyToI32LeHex p2rEdgeS2}")
    for i = 0 to 7 do
        let t = randomCanonPoly ()
        let s2 = Array.init 256 (fun _ -> rng.Next(-4, 5))
        specs.Add($"ring-p2r-rand-{i}", $"ring-p2r:{polyToI32LeHex t}:{polyToI32LeHex s2}")

    // 4. HighBits+w1Encode, LowBitsSub, UseHint+w1Encode for BOTH gamma2 profiles (88 and 32)
    for (gCode, gamma2) in [ ("88", 95232); ("32", 261888) ] do
        let boundaryW = Array.init 256 (fun i ->
            match i with
            | 0 -> 0 | 1 -> 1 | 2 -> gamma2 - 1 | 3 -> gamma2 | 4 -> gamma2 + 1
            | 5 -> 2 * gamma2 - 1 | 6 -> 2 * gamma2 | 7 -> 2 * gamma2 + 1
            | 8 -> Q - gamma2 - 1 | 9 -> Q - gamma2 | 10 -> Q - gamma2 + 1
            | 11 -> Q - 2 | 12 -> Q - 1
            | _ -> (i * 32719 + gamma2) % Q)
        let cs2 = Array.init 256 (fun i -> (i % 393) - 196)
        let hints = Array.init 256 (fun i -> byte (if i % 3 = 0 then 1 else 0))
        specs.Add($"ring-hb-g{gCode}-edge", $"ring-hb:{gCode}:{polyToI32LeHex boundaryW}")
        specs.Add($"ring-lb-g{gCode}-edge", $"ring-lb:{gCode}:{polyToI32LeHex boundaryW}:{polyToI32LeHex cs2}")
        specs.Add($"ring-uh-g{gCode}-edge", $"ring-uh:{gCode}:{polyToI32LeHex boundaryW}:{bytesToHex hints}")
        for i = 0 to 5 do
            let w = randomCanonPoly ()
            let c2 = Array.init 256 (fun _ -> rng.Next(-196, 197))
            let hb = Array.init 256 (fun _ -> byte (rng.Next(0, 2)))
            specs.Add($"ring-hb-g{gCode}-rand-{i}", $"ring-hb:{gCode}:{polyToI32LeHex w}")
            specs.Add($"ring-lb-g{gCode}-rand-{i}", $"ring-lb:{gCode}:{polyToI32LeHex w}:{polyToI32LeHex c2}")
            specs.Add($"ring-uh-g{gCode}-rand-{i}", $"ring-uh:{gCode}:{polyToI32LeHex w}:{bytesToHex hb}")

    // 5. #43 item 2: Direct per-primitive differential checks (ExpandA, ExpandS, ExpandMask, SampleInBall, t1/t0/eta/z/hint codecs, MakeHint at z=-gamma2 with w1!=0)
    let mkHex (n: int) =
        let b = Array.zeroCreate<byte> n
        rng.NextBytes(b)
        bytesToHex b
    specs.Add("ring-expa-0-0", $"ring-expa:{mkHex 32}:0:0")
    specs.Add("ring-expa-3-5", $"ring-expa:{mkHex 32}:3:5")
    specs.Add("ring-exps-eta2", $"ring-exps:2:{mkHex 64}:7")
    specs.Add("ring-exps-eta4", $"ring-exps:4:{mkHex 64}:13")
    specs.Add("ring-expm-g17", $"ring-expm:131072:{mkHex 64}:4")
    specs.Add("ring-expm-g19", $"ring-expm:524288:{mkHex 64}:9")
    specs.Add("ring-sib-39", $"ring-sib:39:{mkHex 32}")
    specs.Add("ring-sib-49", $"ring-sib:49:{mkHex 48}")
    specs.Add("ring-sib-60", $"ring-sib:60:{mkHex 64}")

    let pT1 = Array.init 256 (fun i -> if i = 0 then 0 elif i = 1 then 1023 else rng.Next(0, 1024))
    let pT0 = Array.init 256 (fun i -> if i = 0 then -4095 elif i = 1 then 4096 else rng.Next(-4095, 4097))
    let pEta2 = Array.init 256 (fun i -> (i % 5) - 2)
    let pEta4 = Array.init 256 (fun i -> (i % 9) - 4)
    let pZ18 = Array.init 256 (fun i -> if i = 0 then -131071 elif i = 1 then 131072 else rng.Next(-131071, 131073))
    let pZ20 = Array.init 256 (fun i -> if i = 0 then -524287 elif i = 1 then 524288 else rng.Next(-524287, 524289))
    let hBits = Array.zeroCreate<byte> (4 * 256)
    hBits.[0] <- 1uy; hBits.[127] <- 1uy; hBits.[256 + 42] <- 1uy; hBits.[3 * 256 + 255] <- 1uy
    specs.Add("ring-codec-t1", $"ring-codec-t1:{polyToI32LeHex pT1}")
    specs.Add("ring-codec-t0", $"ring-codec-t0:{polyToI32LeHex pT0}")
    specs.Add("ring-codec-eta2", $"ring-codec-eta:2:{polyToI32LeHex pEta2}")
    specs.Add("ring-codec-eta4", $"ring-codec-eta:4:{polyToI32LeHex pEta4}")
    specs.Add("ring-codec-z18", $"ring-codec-z:131072:{polyToI32LeHex pZ18}")
    specs.Add("ring-codec-z20", $"ring-codec-z:524288:{polyToI32LeHex pZ20}")
    specs.Add("ring-codec-hint", $"ring-codec-hint:4:80:{bytesToHex hBits}")

    for (gCode, gamma2) in [ ("88", 95232); ("32", 261888) ] do
        let r0 = Array.init 256 (fun i ->
            match i with
            | 0 -> -gamma2       // z = -gamma2 with w1 = 0 -> 0
            | 1 -> -gamma2       // z = -gamma2 with w1 = 1 -> 1 (exact #43 boundary!)
            | 2 -> -gamma2       // z = -gamma2 with w1 = 15 -> 1
            | 3 -> -gamma2 - 1   // z < -gamma2 -> 1
            | 4 -> gamma2        // z = +gamma2 -> 0
            | 5 -> gamma2 + 1    // z > +gamma2 -> 1
            | _ -> rng.Next(-gamma2, gamma2 + 1))
        let ct0 = Array.init 256 (fun i -> if i <= 5 then 0 else rng.Next(-gamma2 + 1, gamma2))
        let w1 = Array.init 256 (fun i ->
            match i with
            | 0 -> 0 | 1 -> 1 | 2 -> 15 | 3 -> 0 | 4 -> 5 | 5 -> 0
            | _ -> rng.Next(0, 16))
        specs.Add($"ring-mkhint-g{gCode}-boundary", $"ring-mkhint:{gCode}:{polyToI32LeHex r0}:{polyToI32LeHex ct0}:{polyToI32LeHex w1}")

    Seq.toList specs

let private divInstrRx = Regex(@"\t(i?div[lqwb]?)(?:\s|$)", RegexOptions.Compiled)
let private condJumpRx = Regex(@"\t(j(?:n?e|n?z|n?g|n?ge|n?l|n?le|n?a|n?ae|n?b|n?be|n?c|n?o|n?s|n?p|po|pe))(?:\s|$)", RegexOptions.Compiled)
let private loopBoundJumpRx = Regex(@"\t(jge|jle|jg|jl|jae|jbe|ja|jb)(?:\s|$)", RegexOptions.Compiled)
let private fnHeaderRx = Regex(@"^[0-9a-f]+\s+<([^>]+)>:$", RegexOptions.Compiled)

let private parseDisassemblyFunctions (disasmText: string) : Map<string, string array> =
    let mutable currentName : string option = None
    let currentLines = ResizeArray<string>()
    let acc = Collections.Generic.Dictionary<string, string array>()
    let flush () =
        match currentName with
        | Some name ->
            acc.[name] <- currentLines.ToArray()
            currentLines.Clear()
        | None -> ()
    for rawLine in disasmText.Split([| '\r'; '\n' |]) do
        let m = fnHeaderRx.Match(rawLine)
        if m.Success then
            flush ()
            currentName <- Some m.Groups.[1].Value
        elif currentName.IsSome && not (String.IsNullOrWhiteSpace(rawLine)) then
            currentLines.Add(rawLine)
    flush ()
    acc |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private hasHardwareDivision (lines: string array) : string option =
    lines |> Array.tryFind (fun l -> divInstrRx.IsMatch(l))

let private findConditionalJumps (lines: string array) : string array =
    lines |> Array.filter (fun l -> condJumpRx.IsMatch(l))

let private checkLoopBranchBudget (maxLoopJumps: int) (lines: string array) : string option =
    let jccs = findConditionalJumps lines
    if jccs.Length > maxLoopJumps then
        Some $"found {jccs.Length} conditional jumps (max {maxLoopJumps} loop-bound jumps allowed): {jccs.[maxLoopJumps].Trim()}"
    else
        match jccs |> Array.tryFind (fun l -> not (loopBoundJumpRx.IsMatch(l))) with
        | Some bad -> Some $"non-loop-bound conditional jump found: {bad.Trim()}"
        | None -> None

let private verifyConstantTimeDisassembly
    (binaryPath: string)
    (repoRoot: string)
    (record: bool -> string -> unit)
    (notes: ResizeArray<string>) : Result<unit, string> =
    match runProcess "objdump" repoRoot [ "-d"; binaryPath ] None 60_000 with
    | Error err -> Error $"Failed to run objdump on '{binaryPath}': {err}"
    | Ok r when r.TimedOut -> Error "objdump timed out."
    | Ok r when r.ExitCode <> 0 -> Error $"objdump failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let funcs = parseDisassemblyFunctions r.StdOut
        let findSymbol (suffix: string) =
            let rx = Regex($@"^clef_m\d+_{Regex.Escape(suffix)}$")
            funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> rx.IsMatch(k))

        let extractModulePrefix (anchorSuffix: string) =
            match findSymbol anchorSuffix with
            | None -> None
            | Some (sym, _) ->
                let m = Regex.Match(sym, @"^(clef_m\d+_)")
                if m.Success then Some m.Groups.[1].Value else None

        // 1. Scan EVERY compiled symbol across MlDsaRing, MlDsaVerify, and MlDsa (100%, zero exemptions)
        // plus all runtime modular arithmetic symbols in Modular for hardware div/idiv, and verify
        // no ML-DSA module calls setup-only Modular.modPow / Modular.verifyRingDescriptor.
        let fullScanModules = [
            ("Keccak", "permuteInPlace")
            ("MlDsaRing", "highBits88")
            ("MlDsaSignRing", "power2RoundPoly")
            ("MlDsaVerify", "verifyCore")
            ("MlDsa", "signCore")
        ]
        let mutable totalModuleSyms = 0
        let mutable passedDiv = 0
        let mutable forbiddenSetupCalls = 0
        let setupCallRx = Regex(@"\tcallq?\s+.*<(clef_m\d+_(?:modPow\w*|verifyRingDescriptor))>", RegexOptions.Compiled)
        for (modName, anchor) in fullScanModules do
            match extractModulePrefix anchor with
            | None ->
                record false $"Constant-time gate: anchor symbol '*_{anchor}' for module {modName} missing from ELF binary."
            | Some prefix ->
                let modSyms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(prefix)) |> Seq.toList
                if List.isEmpty modSyms then
                    record false $"Constant-time gate: no symbols found for prefix '{prefix}' ({modName})."
                else
                    for (sym, lines) in modSyms do
                        totalModuleSyms <- totalModuleSyms + 1
                        match hasHardwareDivision lines with
                        | None ->
                            passedDiv <- passedDiv + 1
                            record true ""
                        | Some hit ->
                            record false $"Constant-time violation: hardware division in {sym}: {hit.Trim()}"
                        match lines |> Array.tryFind (fun l -> setupCallRx.IsMatch(l)) with
                        | Some badCall ->
                            forbiddenSetupCalls <- forbiddenSetupCalls + 1
                            record false $"Constant-time violation: ML-DSA runtime symbol {sym} calls setup-only Modular helper: {badCall.Trim()}"
                        | None -> ()

        let runtimeModularSyms = [
            "subIfGe"; "modAdd"; "modSub"; "barrettReduceRaw"; "barrettMulRaw"; "mlDsaBarrett"
        ]
        for name in runtimeModularSyms do
            match findSymbol name with
            | None -> record false $"Constant-time gate: Modular runtime symbol '*_{name}' missing from ELF binary."
            | Some (sym, lines) ->
                totalModuleSyms <- totalModuleSyms + 1
                match hasHardwareDivision lines with
                | None ->
                    passedDiv <- passedDiv + 1
                    record true ""
                | Some hit ->
                    record false $"Constant-time violation: hardware division in {sym}: {hit.Trim()}"

        // 2. Scalar constant-time kernels must contain ZERO conditional jumps.
        let zeroBranchScalars = [
            "subIfGe"; "modAdd"; "modSub"; "barrettReduceRaw"; "barrettMulRaw"
            "toCanonical"; "centerCoeff"; "power2RoundR1"; "power2RoundR0"
            "highBits88"; "highBits32"; "lowBits88"; "lowBits32"
            "makeHintScalar"; "useHint88"; "useHint32"
        ]
        let mutable passedBranch = 0
        for name in zeroBranchScalars do
            match findSymbol name with
            | None -> record false $"Constant-time gate: scalar symbol '*_{name}' missing from ELF binary."
            | Some (sym, lines) ->
                match findConditionalJumps lines |> Array.tryHead with
                | None ->
                    passedBranch <- passedBranch + 1
                    record true ""
                | Some hit -> record false $"Constant-time violation: conditional branch in scalar kernel {sym}: {hit.Trim()}"

        // 3. Isolated secret-touching loops must contain ONLY their exact loop-bound jump (zero secret-bit branches).
        let loopBudgetTargets = [
            ("polyCenter", 1)
            ("polyChknormCentered", 1)
            ("power2RoundPoly", 1)
            ("packT1Loop", 1)
            ("unpackT1Loop", 1)
            ("packT0Loop", 1)
            ("unpackT0Loop", 1)
            ("packEta2Loop", 1)
            ("unpackEta2Loop", 1)
            ("packEta4Loop", 1)
            ("unpackEta4Loop", 1)
            ("packZ18Loop", 1)
            ("unpackZ18Loop", 1)
            ("packZ20Loop", 1)
            ("unpackZ20Loop", 1)
            ("packW1_4BitLoop", 1)
            ("packW1_6BitLoop", 1)
            ("highBitsRow32", 1)
            ("highBitsRow88", 1)
            ("lowBitsSubRow32", 1)
            ("lowBitsSubRow88", 1)
            ("addCenteredPolyLoop", 1)
            ("makeHintRowLoop", 1)
        ]
        let mutable passedLoops = 0
        for (name, maxJumps) in loopBudgetTargets do
            match findSymbol name with
            | None -> record false $"Constant-time gate: isolated loop symbol '*_{name}' missing from ELF binary."
            | Some (sym, lines) ->
                match checkLoopBranchBudget maxJumps lines with
                | None ->
                    passedLoops <- passedLoops + 1
                    record true ""
                | Some reason -> record false $"Constant-time violation in {sym}: {reason}"

        // 4. Self-verifying negative controls for the machine-code gate.
        let fakeDivDisasm = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let fakeSecretBranch = [|
            "  2087f1:\t48 39 f0             \tcmp    %rsi,%rax"
            "  208809:\t0f 8d 84 00 00 00    \tjge    208893 <done>"
            "  2088f1:\t48 83 f8 00          \tcmp    $0x0,%rax"
            "  2088f5:\t75 20                \tjne    208917 <skip>"
        |]
        record (hasHardwareDivision fakeDivDisasm).IsSome "Constant-time gate negative control failed to catch synthetic idiv."
        record (checkLoopBranchBudget 1 fakeSecretBranch).IsSome "Constant-time gate negative control failed to catch secret-dependent jne branch."
        notes.Add($"Machine-code constant-time ELF gate (objdump): {passedDiv}/{totalModuleSyms} symbols across Keccak+MlDsaRing+MlDsaSignRing+MlDsaVerify+MlDsa+Modular(runtime) zero-div/idiv (0 setup-helper calls), {passedBranch}/{zeroBranchScalars.Length} scalar kernels zero-branch, {passedLoops}/{loopBudgetTargets.Length} isolated secret-touching loops exact loop-bound jumps only (+ 2 gate negative controls)")
        Ok ()

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()

    let record (ok: bool) (failureNote: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add(failureNote)

    // 1. Prerequisite: verify pinned upstream provenance (ACVP FIPS 204 + Noble 0.8.0 + Noble hashes 2.5.0)
    match ManifestVerifierSuite.run repoRoot with
    | Error err -> Error $"ML-DSA suite prerequisite manifest check failed: {err}"
    | Ok mf when mf.Failed > 0 -> Error $"ML-DSA suite prerequisite manifest check reported {mf.Failed} failure(s)."
    | Ok _ ->
        let acvpBase =
            Path.Combine(repoRoot, "artifacts/upstream-cache/nist-acvp-fips204-ml-dsa/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files")
        let nobleMlDsaPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-post-quantum/1cafc45fca17e25d922cac777fac18157e5e9000/src/ml-dsa.ts")
        let nobleSha3Path =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src/sha3.ts")
        let nobleHashUtilsPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src/utils.ts")

        if not (Directory.Exists(acvpBase)) || not (File.Exists(nobleMlDsaPath)) then
            Error "Required SHA-256-verified NIST ACVP FIPS 204 or @noble/post-quantum files missing from cache."
        else
            // 2. Compile BOTH verify-only library and full native MlDsaTests binary
            let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.MlDsaTests")
            match runProcess "clef" repoRoot [ "build"; "src/Signature/Fidelity.Cryptography.Signature.Verify.fidproj" ] None 180_000,
                  runProcess "clef" repoRoot [ "build"; "tests/MlDsaTests.fidproj" ] None 180_000 with
            | Error err, _ -> Error err
            | _, Error err -> Error err
            | Ok rv, _ when rv.TimedOut || rv.ExitCode <> 0 ->
                Error $"clef build Signature.Verify.fidproj failed (exit {rv.ExitCode}): {rv.StdErr}{rv.StdOut}"
            | _, Ok rt when rt.TimedOut || rt.ExitCode <> 0 ->
                Error $"clef build tests/MlDsaTests.fidproj failed (exit {rt.ExitCode}): {rt.StdErr}{rt.StdOut}"
            | Ok _, Ok _ ->
                match runProcess binaryPath repoRoot [] None 180_000 with
                | Error err -> Error err
                | Ok r when r.TimedOut -> Error "Native MlDsaTests built-in suite timed out."
                | Ok r when r.ExitCode <> 0 ->
                    Error $"Native MlDsaTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
                | Ok r ->
                    let m = Regex.Match(r.StdOut, @"MlDsaTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                    if not m.Success then
                        Error $"Could not parse MlDsaTests summary from: {r.StdOut}"
                    else
                        let nativePassed = int m.Groups.[1].Value
                        let nativeFailed = int m.Groups.[2].Value
                        passed <- passed + nativePassed
                        failed <- failed + nativeFailed
                        notes.Add($"Native Clef MlDsaTests built-in suite (+ standalone Signature.Verify build): {nativePassed} passed, {nativeFailed} failed")

                        // 3. Official NIST FIPS 204 ACVP corpus (all 615 vectors + native HashML-DSA subset)
                        let kgCases = loadAcvpKeyGenSpecs acvpBase
                        match loadAcvpSigGenSpecs repoRoot acvpBase, loadAcvpSigVerSpecs repoRoot acvpBase with
                        | Error err, _ -> Error err
                        | _, Error err -> Error err
                        | Ok (sgCases, sgNativePh), Ok (svCases, svNativePh) ->
                            let allAcvp = kgCases @ sgCases @ svCases @ sgNativePh @ svNativePh
                            let allSpecs = allAcvp |> List.map (fun (_, spec, _) -> spec)
                            match evalNativeSpecs binaryPath repoRoot allSpecs with
                            | Error err -> Error err
                            | Ok actuals ->
                                let mutable kgPass = 0
                                let mutable sgPass = 0
                                let mutable svPass = 0
                                let mutable natPhPass = 0
                                let mutable acvpFail = 0
                                for idx = 0 to allAcvp.Length - 1 do
                                    let (label, _, expected) = allAcvp.[idx]
                                    let actual = actuals.[idx]
                                    if actual = expected then
                                        passed <- passed + 1
                                        if label.StartsWith("ACVP-keyGen-") then kgPass <- kgPass + 1
                                        elif label.StartsWith("ACVP-sigGen-nativePH-") || label.StartsWith("ACVP-sigVer-nativePH-") then natPhPass <- natPhPass + 1
                                        elif label.StartsWith("ACVP-sigGen-") then sgPass <- sgPass + 1
                                        elif label.StartsWith("ACVP-sigVer-") then svPass <- svPass + 1
                                    else
                                        acvpFail <- acvpFail + 1
                                        failed <- failed + 1
                                        if acvpFail <= 8 then
                                            notes.Add($"{label}: mismatch (actual len={actual.Length}, expected len={expected.Length}, actualPrefix={actual.Substring(0, min 24 actual.Length)}, expPrefix={expected.Substring(0, min 24 expected.Length)})")
                                notes.Add($"Official NIST ACVP FIPS 204 corpus ({kgPass}/{kgCases.Length} keyGen + {sgPass}/{sgCases.Length} sigGen + {svPass}/{svCases.Length} sigVer = {kgPass + sgPass + svPass}/{kgCases.Length + sgCases.Length + svCases.Length}; plus {natPhPass}/{sgNativePh.Length + svNativePh.Length} native-hash HashML-DSA ACVP vectors)")

                                // 3b. Live native negative controls on real ACVP ML-DSA-65 vectors
                                let liveCase =
                                    svCases
                                    |> List.tryFind (fun (lbl, _, exp) -> lbl.StartsWith("ACVP-sigVer-pure-ML-DSA-65-") && exp = "1")
                                let liveSkCase =
                                    kgCases
                                    |> List.tryFind (fun (lbl, _, _) -> lbl.StartsWith("ACVP-keyGen-ML-DSA-65-"))
                                match liveCase, liveSkCase with
                                | Some (_, verSpec, _), Some (_, _, pkSk) ->
                                    let vParts = verSpec.Split(':')
                                    let pkHex = vParts.[2]
                                    let msgHex = vParts.[3]
                                    let ctxHex = vParts.[4]
                                    let sigBytes = Convert.FromHexString(vParts.[5])
                                    // Mutate 1: flip 1 bit in cTilde -> SignatureInvalid
                                    let sigBadC = Array.copy sigBytes
                                    sigBadC.[0] <- sigBadC.[0] ^^^ 0x01uy
                                    // Mutate 2: non-canonical hint (ki > omega = 55) -> MalformedSignature
                                    let sigBadHint = Array.copy sigBytes
                                    sigBadHint.[sigBadHint.Length - 1] <- 56uy
                                    // Mutate 3: out-of-bound z norm (z[0] = gamma1 - 0 = 524288 >= gamma1 - beta) -> MalformedSignature
                                    // UnpackZ20: z[0] = 524288 - (b0 | b1<<8 | (b2&0xf)<<16), so setting b0=b1=0, b2&=0xf0 makes z[0]=524288!
                                    let sigBadZ = Array.copy sigBytes
                                    sigBadZ.[48] <- 0uy
                                    sigBadZ.[49] <- 0uy
                                    sigBadZ.[50] <- sigBadZ.[50] &&& 0xf0uy
                                    // Mutate 4: truncated pk -> MalformedPublicKey
                                    let shortPkHex = pkHex.Substring(0, 64)
                                    // Mutate 5: context length 256 -> InvalidContextLength
                                    let longCtxHex = String.replicate 512 "aa"
                                    // Mutate 6: corrupted sk eta coefficient -> err
                                    let skBytes = Convert.FromHexString(pkSk.Split(':').[1])
                                    skBytes.[128] <- 0xffuy
                                    let negSpecs = [
                                        $"ver-pure-tag:65:{pkHex}:{msgHex}:{ctxHex}:{bytesToHex sigBadC}"
                                        $"ver-pure-tag:65:{pkHex}:{msgHex}:{ctxHex}:{bytesToHex sigBadHint}"
                                        $"ver-pure-tag:65:{pkHex}:{msgHex}:{ctxHex}:{bytesToHex sigBadZ}"
                                        $"ver-pure-tag:65:{shortPkHex}:{msgHex}:{ctxHex}:{vParts.[5]}"
                                        $"ver-pure-tag:65:{pkHex}:{msgHex}:{longCtxHex}:{vParts.[5]}"
                                        $"getpk:65:{bytesToHex skBytes}"
                                    ]
                                    match evalNativeSpecs binaryPath repoRoot negSpecs with
                                    | Error err -> record false $"Live ACVP negative controls failed to execute: {err}"
                                    | Ok negOut ->
                                        let expectedNegs = [|
                                            ("invalid", "Live neg 1: flipped cTilde")
                                            ("malformed-sig", "Live neg 2: non-canonical hint")
                                            ("malformed-sig", "Live neg 3: out-of-bound z norm")
                                            ("malformed-pk", "Live neg 4: short pk")
                                            ("bad-ctx", "Live neg 5: 256B ctx")
                                            ("err", "Live neg 6: malformed sk eta")
                                        |]
                                        let mutable negPass = 0
                                        for ni = 0 to expectedNegs.Length - 1 do
                                            let (expTag, lbl) = expectedNegs.[ni]
                                            let ok = negOut.[ni] = expTag
                                            if ok then negPass <- negPass + 1
                                            record ok $"{lbl} expected '{expTag}', got '{negOut.[ni]}'"
                                        notes.Add($"Live native negative controls on mutated ACVP ML-DSA-65 vectors (flipped cTilde, non-canonical hint, out-of-bound z norm, short pk, 256B ctx, malformed sk eta): {negPass}/{expectedNegs.Length} passed")
                                | _ ->
                                    record false "Could not locate ACVP ML-DSA-65 positive vectors for live negative controls."

                                // 3c. Machine-code constant-time ELF gate via objdump
                                match verifyConstantTimeDisassembly binaryPath repoRoot record notes with
                                | Error err -> record false err
                                | Ok () -> ()

                                // 4. Bit-for-bit Ring Differential Suite vs SHA-256-verified @noble/post-quantum 0.8.0 (#13)
                                let ringCases = buildRingDifferentialSpecs ()
                                let ringSpecs = ringCases |> List.map snd
                                match evalNativeSpecs binaryPath repoRoot ringSpecs, evalNobleMlDsa nobleMlDsaPath nobleSha3Path nobleHashUtilsPath repoRoot ringSpecs with
                                | Error err, _ -> Error err
                                | _, Error err -> Error err
                                | Ok clefRing, Ok nobleRing ->
                                    let mutable ringPass = 0
                                    let mutable ringFail = 0
                                    for idx = 0 to ringCases.Length - 1 do
                                        let (label, _) = ringCases.[idx]
                                        if clefRing.[idx] = nobleRing.[idx] then
                                            ringPass <- ringPass + 1
                                            passed <- passed + 1
                                        else
                                            ringFail <- ringFail + 1
                                            failed <- failed + 1
                                            if ringFail <= 8 then
                                                notes.Add($"Ring diff {label}: mismatch (clef={clefRing.[idx].Substring(0, min 24 clefRing.[idx].Length)}, noble={nobleRing.[idx].Substring(0, min 24 nobleRing.[idx].Length)})")
                                    notes.Add($"Ring differential (#48 attribution): {ringPass}/{ringCases.Length} matched bit-for-bit -- verbatim @noble/post-quantum 0.8.0 src/ml-dsa.ts __tests (NTT/INTT/MultiplyNTTs/Power2Round/HighBits+w1Pack/LowBitsSub/UseHint) + harness transcription of Noble ml-dsa.ts over verbatim @noble/hashes 2.5.0 SHAKE (ExpandA/ExpandS/ExpandMask/SampleInBall/MakeHint/t1+t0+eta+z+hint codecs)")

                                    // 5. Cross-Interop Differential Suite vs @noble/post-quantum 0.8.0 (#14)
                                    let rng = Random(20261214)
                                    let pCodes = [ "44"; "65"; "87" ]
                                    let kgSpecs = ResizeArray<string * string>()
                                    let msgs = ResizeArray<string>()
                                    let ctxs = ResizeArray<string>()
                                    let rnds = ResizeArray<string>()
                                    let mus = ResizeArray<string>()
                                    for pCode in pCodes do
                                        for trial = 0 to 2 do
                                            let seed = Array.zeroCreate<byte> 32
                                            let msg = Array.zeroCreate<byte> (29 + trial * 37)
                                            let ctx = Array.zeroCreate<byte> (trial * 19)
                                            let rnd = Array.zeroCreate<byte> 32
                                            let mu = Array.zeroCreate<byte> 64
                                            rng.NextBytes(seed); rng.NextBytes(msg); rng.NextBytes(ctx); rng.NextBytes(rnd); rng.NextBytes(mu)
                                            kgSpecs.Add($"{pCode}-t{trial}", $"kg:{pCode}:{bytesToHex seed}")
                                            msgs.Add(bytesToHex msg)
                                            ctxs.Add(bytesToHex ctx)
                                            rnds.Add(if trial = 0 then String.replicate 64 "0" else bytesToHex rnd)
                                            mus.Add(bytesToHex mu)

                                    let kgSpecList = kgSpecs |> Seq.map snd |> Seq.toList
                                    match evalNativeSpecs binaryPath repoRoot kgSpecList, evalNobleMlDsa nobleMlDsaPath nobleSha3Path nobleHashUtilsPath repoRoot kgSpecList with
                                    | Error err, _ -> Error err
                                    | _, Error err -> Error err
                                    | Ok clefKgs, Ok nobleKgs ->
                                        let signPureSpecs = ResizeArray<string>()
                                        let signMuSpecs = ResizeArray<string>()
                                        let signPhSpecs = ResizeArray<string>()
                                        let mutable interopPass = 0
                                        let mutable interopTotal = 0
                                        for idx = 0 to kgSpecs.Count - 1 do
                                            let (tag, _) = kgSpecs.[idx]
                                            let pCode = tag.Split('-').[0]
                                            interopTotal <- interopTotal + 1
                                            if clefKgs.[idx] = nobleKgs.[idx] then
                                                interopPass <- interopPass + 1
                                                passed <- passed + 1
                                            else
                                                failed <- failed + 1
                                                notes.Add($"Cross-interop keygen {tag}: Clef vs Noble mismatch")
                                            let sk = clefKgs.[idx].Split(':').[1]
                                            signPureSpecs.Add($"sign-pure:{pCode}:{sk}:{msgs.[idx]}:{ctxs.[idx]}:{rnds.[idx]}")
                                            signMuSpecs.Add($"sign-mu:{pCode}:{sk}:{mus.[idx]}:{rnds.[idx]}")
                                            let phAlg = if idx % 2 = 0 then "sha3-512" else "shake256"
                                            signPhSpecs.Add($"sign-ph-native:{pCode}:{phAlg}:{sk}:{msgs.[idx]}:{ctxs.[idx]}:{rnds.[idx]}")

                                        let allSignSpecs = (Seq.toList signPureSpecs) @ (Seq.toList signMuSpecs) @ (Seq.toList signPhSpecs)
                                        match evalNativeSpecs binaryPath repoRoot allSignSpecs,
                                              evalNobleMlDsa nobleMlDsaPath nobleSha3Path nobleHashUtilsPath repoRoot allSignSpecs with
                                        | Error err, _ -> Error err
                                        | _, Error err -> Error err
                                        | Ok clefSigs, Ok nobleSigs ->
                                            let n = kgSpecs.Count
                                            let verNobleSpecs = ResizeArray<string>() // Clef sig -> Noble verify
                                            let verClefSpecs = ResizeArray<string>()  // Noble sig -> Clef verify
                                            for idx = 0 to allSignSpecs.Length - 1 do
                                                interopTotal <- interopTotal + 1
                                                if clefSigs.[idx] = nobleSigs.[idx] then
                                                    interopPass <- interopPass + 1
                                                    passed <- passed + 1
                                                else
                                                    failed <- failed + 1
                                                    notes.Add($"Cross-interop sign #{idx}: Clef vs Noble mismatch")
                                            for idx = 0 to n - 1 do
                                                let (tag, _) = kgSpecs.[idx]
                                                let pCode = tag.Split('-').[0]
                                                let pk = clefKgs.[idx].Split(':').[0]
                                                let phAlg = if idx % 2 = 0 then "sha3-512" else "shake256"
                                                verNobleSpecs.Add($"ver-pure:{pCode}:{pk}:{msgs.[idx]}:{ctxs.[idx]}:{clefSigs.[idx]}")
                                                verClefSpecs.Add($"ver-pure:{pCode}:{pk}:{msgs.[idx]}:{ctxs.[idx]}:{nobleSigs.[idx]}")
                                                verNobleSpecs.Add($"ver-mu:{pCode}:{pk}:{mus.[idx]}:{clefSigs.[n + idx]}")
                                                verClefSpecs.Add($"ver-mu:{pCode}:{pk}:{mus.[idx]}:{nobleSigs.[n + idx]}")
                                                verNobleSpecs.Add($"ver-ph-native:{pCode}:{phAlg}:{pk}:{msgs.[idx]}:{ctxs.[idx]}:{clefSigs.[2 * n + idx]}")
                                                verClefSpecs.Add($"ver-ph-native:{pCode}:{phAlg}:{pk}:{msgs.[idx]}:{ctxs.[idx]}:{nobleSigs.[2 * n + idx]}")

                                            match evalNobleMlDsa nobleMlDsaPath nobleSha3Path nobleHashUtilsPath repoRoot (Seq.toList verNobleSpecs),
                                                  evalNativeSpecs binaryPath repoRoot (Seq.toList verClefSpecs) with
                                            | Error err, _ -> Error err
                                            | _, Error err -> Error err
                                            | Ok nobleVer, Ok clefVer ->
                                                for idx = 0 to verNobleSpecs.Count - 1 do
                                                    interopTotal <- interopTotal + 2
                                                    if nobleVer.[idx] = "1" then interopPass <- interopPass + 1; passed <- passed + 1
                                                    else failed <- failed + 1; notes.Add($"Cross-interop Clef->Noble verify #{idx} failed")
                                                    if clefVer.[idx] = "1" then interopPass <- interopPass + 1; passed <- passed + 1
                                                    else failed <- failed + 1; notes.Add($"Cross-interop Noble->Clef verify #{idx} failed")
                                                notes.Add($"Cross-interop vs @noble/post-quantum 0.8.0 (ML-DSA-44/65/87 x 3 trials: keygen + pure/extMu/HashML-DSA sign + bidirectional verify): {interopPass}/{interopTotal} matched")
                                                Ok {
                                                    Name = "MlDsaAcvpAndNobleDifferential"
                                                    Passed = passed
                                                    Failed = failed
                                                    Notes = Seq.toList notes
                                                }
