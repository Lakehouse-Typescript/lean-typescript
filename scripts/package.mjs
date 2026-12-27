import { execFileSync } from "node:child_process";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { join, resolve } from "node:path";
import assert from "node:assert/strict";

const npm = process.platform === "win32" ? "npm.cmd" : "npm";
const root = resolve("artifacts");
await mkdir(root, { recursive: true });
const dir = await mkdtemp(join(root, "consumer-"));
try {
  const [pkg] = JSON.parse(
    execFileSync(
      npm,
      ["pack", "--silent", "--json", "--pack-destination", dir],
      { encoding: "utf8" },
    ),
  );
  const paths = pkg.files.map((f) => f.path);
  for (const f of [
    "LICENSE",
    "README.md",
    "FEATURES.md",
    "dist/index.d.ts",
    "dist/node.d.ts",
    "dist/cli.js",
    "examples/Proofs.lean",
  ])
    assert.ok(paths.includes(f), f + " missing from package");
  assert.ok(!paths.some((p) => /^(src|test|node_modules|artifacts)\//.test(p)));
  await writeFile(
    join(dir, "package.json"),
    JSON.stringify({ private: true, type: "module" }),
  );
  execFileSync(
    npm,
    [
      "install",
      "--ignore-scripts",
      "--offline",
      "--no-audit",
      "--no-fund",
      join(dir, pkg.filename),
    ],
    { cwd: dir, stdio: "pipe" },
  );
  const consumer = await readFile("examples/client.ts", "utf8");
  await writeFile(join(dir, "client.ts"), consumer);
  await writeFile(
    join(dir, "tsconfig.json"),
    JSON.stringify({
      compilerOptions: {
        module: "NodeNext",
        target: "ES2022",
        strict: true,
        types: [],
        lib: ["ES2023", "DOM"],
      },
      include: ["client.ts"],
    }),
  );
  execFileSync(resolve("node_modules/.bin/tsc"), ["--project", dir], {
    cwd: dir,
    stdio: "inherit",
  });
  const result = execFileSync(process.execPath, ["client.js"], {
    cwd: dir,
    encoding: "utf8",
  });
  assert.match(result, /Nat → Nat 81 Eq.refl/);
  const bin = join(dir, "node_modules/.bin/lean-ts");
  const file = join(dir, "node_modules/lean-typescript/examples/Proofs.lean");
  const output = execFileSync(bin, ["--json", file], {
    cwd: dir,
    encoding: "utf8",
  });
  assert.deepEqual(JSON.parse(output).output, ["42", "55", String(2n ** 100n)]);
  console.log(
    pkg.filename +
      " passed a clean install, typed consumer and CLI check (" +
      pkg.size +
      " bytes packed)",
  );
} finally {
  await rm(dir, { recursive: true, force: true });
}
