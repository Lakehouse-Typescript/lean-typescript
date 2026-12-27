import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { checkWithLean } from "lean-typescript/node";

const cli = fileURLToPath(new URL("../dist/cli.js", import.meta.url));
function run(args, input = "") {
  return spawnSync(process.execPath, [cli, ...args], {
    input,
    encoding: "utf8",
  });
}

test("CLI loads files, handles standard input and separates stdout from stderr", () => {
  const file = run(["examples/Proofs.lean"]);
  assert.equal(file.status, 0, file.stderr);
  assert.match(file.stdout, /42\n55\n.*\nChecked 12 declarations/);
  assert.equal(file.stderr, "");
  const stdio = run(["-"], "#eval 6 * 7");
  assert.equal(stdio.stdout, "42\n");
  const empty = run([], "");
  assert.equal(empty.status, 0);
  const bad = run([], "\nexample : 2 = 5 := by rfl");
  assert.equal(bad.status, 1);
  assert.match(bad.stderr, /<stdin>:2:\d+: error: Reflexivity failed/);
  assert.equal(bad.stdout, "");
});

test("expression flags, help, structured diagnostics and usage errors", () => {
  assert.match(run(["--help"]).stdout, /Usage: lean-ts/);
  assert.equal(run(["--eval", "3 ^ 6"]).stdout, "729\n");
  assert.match(run(["--check", "Nat.succ"]).stdout, /Nat → Nat/);
  const result = run(["--json"], "theorem hole : False := by sorry");
  assert.equal(result.status, 1);
  assert.equal(result.stderr, "");
  assert.match(JSON.parse(result.stdout).diagnostics[0].message, /Incomplete/);
  const missing = run(["--json", "absent.lean"]);
  assert.equal(missing.status, 2);
  assert.equal(JSON.parse(missing.stdout).ok, false);
  for (const args of [["--bad"], ["a", "b"], ["--eval", "4", "--check", "Nat"]])
    assert.equal(run(args).status, 2);
});

test("optional compiler reports missing binaries, validates limits and honors pre-abort", async () => {
  await assert.rejects(
    checkWithLean("", { lean: "./missing-lean-executable" }),
    { code: "ENOENT" },
  );
  await assert.rejects(checkWithLean("", { timeoutMs: 0 }), RangeError);
  await assert.rejects(checkWithLean("", { maxOutputBytes: -1 }), RangeError);
  await assert.rejects(checkWithLean("", { signal: AbortSignal.abort() }), {
    name: "AbortError",
  });
});
