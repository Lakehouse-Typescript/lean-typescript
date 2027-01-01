// Run `npm run demo` from the repository root.

import { Lean } from "lean-typescript";

const lean = new Lean();
const start = lean.proof("∀ (P Q : Prop), P ∧ Q → Q ∧ P");
const introduced = start.step("intro P Q h");
const split = introduced.step("constructor");
console.log(split.goals.map((goal) => goal.observation).join("\n\n"));

const proof = split.step("exact h.2").step("exact h.1");
console.log("\nProof term\n" + proof.term);

const direct = introduced.step("exact ⟨h.2, h.1⟩");
if (!direct.done || !proof.done) throw new Error("Open goals remain");
