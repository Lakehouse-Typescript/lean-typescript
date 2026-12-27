import { spawn } from "node:child_process";
import { resolve } from "node:path";
import type { Diagnostic, Position } from "./errors.js";

export interface CompilerOptions {
  /** Lean executable. Defaults to LEAN_BIN or lean on PATH. */
  lean?: string;
  /** Run through Lake, optionally specifying the Lake executable. */
  lake?: boolean | string;
  cwd?: string;
  signal?: AbortSignal;
  timeoutMs?: number;
  maxOutputBytes?: number;
  warningsAsErrors?: boolean;
}
export interface CompilerDiagnostic extends Diagnostic {
  file?: string;
  end?: Position;
  kind?: string;
}
export interface CompilerResult {
  ok: boolean;
  exitCode: number;
  output: string[];
  diagnostics: CompilerDiagnostic[];
}

function position(pos: { line: number; column: number }): Position {
  return { line: pos.line, column: pos.column + 1 };
}

function report(
  stdout: string,
  stderr: string,
  exitCode: number,
  strict: boolean,
): CompilerResult {
  const diagnostics: CompilerDiagnostic[] = [];
  const output: string[] = [];
  for (const line of stdout.split(/\r?\n/)) {
    if (!line) continue;
    let item;
    try {
      item = JSON.parse(line);
    } catch {
      output.push(line);
      continue;
    }
    if (!item || typeof item.data !== "string" || !item.pos || !item.severity) {
      output.push(line);
      continue;
    }
    if (item.severity === "information") {
      output.push(item.data);
      continue;
    }
    const d: CompilerDiagnostic = {
      ...position(item.pos),
      message: item.data,
      severity:
        item.severity === "error" || item.kind === "hasSorry" || strict
          ? "error"
          : "warning",
    };
    if (item.endPos) d.end = position(item.endPos);
    if (item.fileName) d.file = item.fileName;
    if (item.kind) d.kind = item.kind;
    diagnostics.push(d);
  }
  if (stderr.trim())
    diagnostics.push({
      line: 1,
      column: 1,
      severity: exitCode || strict ? "error" : "warning",
      message: stderr.trim(),
    });
  if (exitCode && !diagnostics.some((d) => d.severity === "error")) {
    diagnostics.push({
      line: 1,
      column: 1,
      severity: "error",
      message: output.join("\n") || "Lean exited with code " + exitCode,
    });
  }
  return {
    ok: exitCode === 0 && !diagnostics.some((d) => d.severity === "error"),
    exitCode,
    output,
    diagnostics,
  };
}

function compile(
  input: { source: string } | { file: string },
  options: CompilerOptions,
): Promise<CompilerResult> {
  const {
    cwd,
    signal,
    timeoutMs = 30_000,
    maxOutputBytes = 8 * 1024 * 1024,
  } = options;
  if (
    !Number.isSafeInteger(timeoutMs) ||
    timeoutMs <= 0 ||
    timeoutMs > 2_147_483_647
  )
    throw new RangeError("Invalid timeoutMs");
  if (!Number.isSafeInteger(maxOutputBytes) || maxOutputBytes <= 0)
    throw new RangeError("Invalid maxOutputBytes");
  signal?.throwIfAborted();
  const lean = options.lean ?? process.env.LEAN_BIN ?? "lean";
  const lake =
    typeof options.lake === "string"
      ? options.lake
      : (process.env.LAKE_BIN ?? "lake");
  const args = [
    "--json",
    "-EhasSorry",
    "source" in input ? "--stdin" : resolve(cwd ?? ".", input.file),
  ];
  if (options.lake) args.unshift("env", lean);
  const executable = options.lake ? lake : lean;
  return new Promise((accept, reject) => {
    const separate = process.platform !== "win32";
    const child = spawn(executable, args, {
      cwd,
      detached: separate,
      stdio: "pipe",
    });
    const stdout: Buffer[] = [],
      stderr: Buffer[] = [];
    let bytes = 0;
    let stopped = false;
    function stop(error: unknown) {
      if (stopped) return;
      stopped = true;
      // Include the compiler subprocess when running through Lake.
      if (child.pid && separate) {
        try {
          process.kill(-child.pid, "SIGKILL");
        } catch {
          child.kill("SIGKILL");
        }
      } else child.kill("SIGKILL");
      reject(error);
    }
    function collect(target: Buffer[], data: Buffer) {
      bytes += data.byteLength;
      if (bytes > maxOutputBytes)
        stop(new Error("Lean exceeded the output limit"));
      else target.push(data);
    }
    const abort = () => stop(signal?.reason);
    const timer = setTimeout(
      () => stop(new Error("Lean timed out after " + timeoutMs + " ms")),
      timeoutMs,
    );
    signal?.addEventListener("abort", abort, { once: true });
    child.stdout.on("data", (data: Buffer) => collect(stdout, data));
    child.stderr.on("data", (data: Buffer) => collect(stderr, data));
    child.on("error", reject);
    child.stdin.on("error", (err: NodeJS.ErrnoException) => {
      if (err.code !== "EPIPE") stop(err);
    });
    child.on("close", (code, bySignal) => {
      clearTimeout(timer);
      signal?.removeEventListener("abort", abort);
      if (stopped) return;
      if (code === null) reject(new Error("Lean terminated by " + bySignal));
      else
        accept(
          report(
            Buffer.concat(stdout).toString(),
            Buffer.concat(stderr).toString(),
            code,
            options.warningsAsErrors ?? false,
          ),
        );
    });
    child.stdin.end("source" in input ? input.source : undefined);
  });
}

/** Invoke the installed compiler on trusted Lean source. */
export async function checkWithLean(
  source: string,
  options: CompilerOptions = {},
): Promise<CompilerResult> {
  return compile({ source }, options);
}

/** Check a file in its project context, preserving file names in messages. */
export async function checkFileWithLean(
  file: string,
  options: CompilerOptions = {},
): Promise<CompilerResult> {
  return compile({ file }, options);
}
