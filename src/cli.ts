#!/usr/bin/env node
import { createRequire } from "node:module";
import { readFile } from "node:fs/promises";
import { text } from "node:stream/consumers";
import { parseArgs } from "node:util";
import { check } from "./index.js";
import { checkFileWithLean, checkWithLean } from "./node.js";

const usage = `Usage: lean-ts [options] [file.lean | -]
       lean-ts [options] --eval EXPR
       lean-ts [options] --check EXPR

Read a file or standard input. Use the standalone TypeScript checker by default.

  --eval EXPR     Evaluate an expression
  --check EXPR    Infer an expression's type
  --json          Print a machine-readable result
  --lean          Use the installed Lean compiler for trusted source
  --lake          Run Lean through the current Lake project
  -h, --help      Show this help
  --version       Print the installed version

Example:
  lean-ts --eval "6 * 7"

Set LEAN_BIN or LAKE_BIN to select a specific executable.`;

async function main() {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      eval: { type: "string" },
      check: { type: "string" },
      json: { type: "boolean" },
      lean: { type: "boolean" },
      lake: { type: "boolean" },
      help: { type: "boolean", short: "h" },
      version: { type: "boolean" },
    },
  });
  if (values.version)
    return console.log(
      createRequire(import.meta.url)("../package.json").version,
    );
  if (values.help) {
    console.log(usage);
    return;
  }
  if (
    positionals.length +
      Number(values.eval !== undefined) +
      Number(values.check !== undefined) >
    1
  )
    throw new Error("Choose one input file, --eval, or --check");
  const file = positionals[0] ?? "-";
  const options = { lake: !!values.lake };
  const official = values.lean || values.lake;
  async function source() {
    if (values.eval !== undefined) return "#eval " + values.eval;
    if (values.check !== undefined) return "#check " + values.check;
    return file === "-" ? text(process.stdin) : readFile(file, "utf8");
  }
  const result = official
    ? file === "-"
      ? await checkWithLean(await source(), options)
      : await checkFileWithLean(file, options)
    : check(await source());
  if (values.json) console.log(JSON.stringify(result));
  else {
    for (const message of result.output) console.log(message);
    for (const d of result.diagnostics) {
      const path =
        "file" in d && d.file ? d.file : file === "-" ? "<stdin>" : file;
      console.error(
        path +
          ":" +
          d.line +
          ":" +
          d.column +
          ": " +
          d.severity +
          ": " +
          d.message,
      );
    }
    if (result.ok && "declarations" in result && result.declarations.length)
      console.log(
        "Checked " +
          result.declarations.length +
          " declaration" +
          (result.declarations.length === 1 ? "" : "s"),
      );
    else if (result.ok && !result.output.length) console.log("OK");
  }
  if (!result.ok) process.exitCode = 1;
}

main().catch((error: unknown) => {
  const message = error instanceof Error ? error.message : String(error);
  if (process.argv.includes("--json"))
    console.log(JSON.stringify({ ok: false, error: message }));
  else if (
    error instanceof Error &&
    "code" in error &&
    error.code === "ERR_PARSE_ARGS_UNKNOWN_OPTION"
  )
    console.error(
      `lean-ts: ${message.split(". To specify a positional argument")[0]}\nRun lean-ts --help for usage.`,
    );
  else console.error("lean-ts: " + message);
  process.exitCode = 2;
});
