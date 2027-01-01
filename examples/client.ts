import { Lean, type CheckResult, type ProofState } from "lean-typescript";
import { checkWithLean, type CompilerResult } from "lean-typescript/node";

const lean = new Lean();
const source = "def square (x : Nat) : Nat := x * x";
const checked: CheckResult = lean.check(source);
if (!checked.ok) throw new Error(checked.diagnostics[0].message);
const proof: ProofState = lean.proof("square 9 = 81").step("rfl");
if (!proof.done) {
  throw new Error(proof.goals[0].observation);
}
const term: string = proof.term;
console.log(lean.infer("square"), lean.evaluate("square 9"), term);

export async function verify(): Promise<CompilerResult> {
  return checkWithLean(source + "\nexample : square 9 = 81 := by rfl");
}
