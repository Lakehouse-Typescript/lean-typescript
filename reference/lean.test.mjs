import { test } from "node:test";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { spawnSync } from "node:child_process";
import { check } from "lean-typescript";
import { checkFileWithLean, checkWithLean } from "lean-typescript/node";
import { arithmetic } from "../dist/library.js";

const file = "examples/Proofs.lean";
test("demo proofs, definitions and values agree with Lean", async () => {
  const local = check(await readFile(file, "utf8"));
  const official = await checkFileWithLean(file);
  assert.ok(local.ok, JSON.stringify(local.diagnostics));
  assert.ok(official.ok, JSON.stringify(official.diagnostics));
  assert.deepEqual(official.output, local.output);
  assert.deepEqual(official.diagnostics, []);
});

test("each arithmetic lemma is independently accepted by Lean", async () => {
  const source = "namespace Checked\n" + arithmetic + "\nend Checked";
  const result = await checkWithLean(source);
  assert.ok(result.ok, JSON.stringify(result.diagnostics));
  assert.equal((arithmetic.match(/^theorem /gm) ?? []).length, 11);
});

test("closed arithmetic, conditionals and decisions have the same results", async () => {
  const expressions = [
    "2 ^ 3 ^ 2",
    "4 - 9",
    "17 / 0",
    "17 % 0",
    "0 ^ 0",
    "if 7 > 3 then 9 else 4",
    "true != false",
    "decide (2 < 5 ∧ 3 ≠ 4)",
  ];
  for (let i = 0; i < 24; i++) {
    const a = String(17n ** BigInt(i + 2)),
      b = String(i * 13);
    expressions.push("(" + a + " * 19 + " + b + ") % " + (i + 17));
  }
  const source = expressions.map((x) => "#eval " + x).join("\n");
  const local = check(source),
    official = await checkWithLean(source);
  assert.ok(local.ok, JSON.stringify(local.diagnostics));
  assert.ok(official.ok, JSON.stringify(official.diagnostics));
  assert.deepEqual(local.output, official.output);
});

test("native and official checkers reject each invalid proof and flag holes", async () => {
  const rejected = [
    "example : 0 = 1 := by rfl",
    "example (P Q : Prop) (h : P) : Q := h",
    "example (P Q : Prop) (hp : P) : P ∧ Q := by constructor; exact hp",
    "example (x : Nat) : 0 + x = x := by rfl",
    "example : False := by sorry",
    "example : False := by admit",
    "example : 2 = 3 := by decide",
    "variable (h : False)\ntheorem bad : False := h",
    "def bad : Type := Type",
  ];
  for (const source of rejected) {
    const local = check(source);
    assert.equal(local.ok, false, source);
    const result = await checkWithLean(source);
    assert.equal(result.ok, false, source);
    assert.ok(
      result.diagnostics.some(
        (d) => d.severity === "error" && d.line >= 1 && d.column >= 1,
      ),
    );
    if (/sorry|admit/.test(source))
      assert.ok(result.diagnostics.some((d) => d.kind === "hasSorry"));
  }
});

test("full compiler accepts imports and syntax beyond the standalone core", async () => {
  const source =
    "import Std\n#eval [1, 2, 3].map (· + 1)\nexample (a b : Nat) : a + b = b + a := by omega";
  assert.equal(check(source).ok, false);
  const result = await checkWithLean(source);
  assert.ok(result.ok, JSON.stringify(result.diagnostics));
  assert.deepEqual(result.output, ["[2, 3, 4]"]);
});

test("warnings retain source ranges and can be elevated", async () => {
  const source = "def proofAsDef : True := True.intro";
  const normal = await checkWithLean(source);
  assert.equal(normal.ok, true);
  assert.equal(normal.diagnostics[0].severity, "warning");
  assert.equal(normal.diagnostics[0].line, 1);
  assert.equal(normal.diagnostics[0].column, 1);
  assert.ok(normal.diagnostics[0].end.column > 1);
  const strict = await checkWithLean(source, { warningsAsErrors: true });
  assert.equal(strict.ok, false);
  assert.equal(strict.diagnostics[0].severity, "error");
});

test("output limit, timeout and cancellation stop the child", async () => {
  await assert.rejects(
    checkWithLean("#check Nat", { maxOutputBytes: 5 }),
    /output limit/,
  );
  await assert.rejects(
    checkWithLean("#check Nat", { timeoutMs: 1 }),
    /timed out/,
  );
  const controller = new AbortController();
  const pending = checkWithLean("#check Nat", { signal: controller.signal });
  controller.abort();
  await assert.rejects(pending, { name: "AbortError" });
});

test("compiler CLI and Lake pass through machine-readable results", async () => {
  const result = spawnSync(
    process.execPath,
    ["dist/cli.js", "--json", "--lean", file],
    { encoding: "utf8" },
  );
  assert.equal(result.status, 0, result.stderr + result.stdout);
  assert.equal(JSON.parse(result.stdout).ok, true);
  const lake = await checkWithLean("#eval 21 * 2", { lake: true });
  assert.equal(lake.ok, true, JSON.stringify(lake.diagnostics));
  assert.deepEqual(lake.output, ["42"]);
});
