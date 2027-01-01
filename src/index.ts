import {
  lam,
  occurs,
  pi,
  pretty,
  type Context,
  type Expr,
  type Local,
} from "./expr.js";
import { Elaborator } from "./elaborator.js";
import {
  fail,
  LeanError,
  located,
  type Diagnostic,
  type Position,
} from "./errors.js";
import { arithmetic } from "./library.js";
import { Kernel } from "./kernel.js";
import {
  commandGroups,
  parseTerm,
  Parser,
  tokenize,
  type Token,
} from "./parser.js";
import { builtin, type Declaration } from "./prelude.js";
import { describe, execute, initial, type State } from "./tactics.js";

export { LeanError } from "./errors.js";
export type { Diagnostic, Position } from "./errors.js";

export interface LeanOptions {
  /** Kernel step budget per command or interactive step. */
  maxSteps?: number;
}
export interface CheckedDeclaration extends Position {
  kind: "def" | "abbrev" | "theorem" | "example";
  name: string | null;
  type: string;
}
export interface CheckResult {
  ok: boolean;
  declarations: CheckedDeclaration[];
  output: string[];
  diagnostics: Diagnostic[];
}
export interface ProofGoal {
  hypotheses: readonly { name: string; type: string }[];
  target: string;
  observation: string;
}

export type ProofState = {
  /** Return a new snapshot. The original remains available for other branches. */
  step(tactics: string): ProofState;
} & (
  | {
      readonly done: true;
      readonly goals: readonly [];
      /** Display form of the proof term after kernel validation. */
      readonly term: string;
    }
  | {
      readonly done: false;
      readonly goals: readonly [ProofGoal, ...ProofGoal[]];
      readonly term: null;
    }
);

function hasGoals(goals: ProofGoal[]): goals is [ProofGoal, ...ProofGoal[]] {
  return goals.length > 0;
}

function snapshot(
  decls: ReadonlyMap<string, Declaration>,
  steps: number,
  target: Expr,
  state: State,
): ProofState {
  function step(tactics: string): ProofState {
    const e = new Elaborator(new Kernel(decls, steps));
    return snapshot(decls, steps, target, execute(e, state, tokenize(tactics)));
  }
  const goals = state.goals.map((g) => ({
    hypotheses: g.ctx.map((l) => ({
      name: l.variable.name,
      type: pretty(l.type, g.ctx),
    })),
    target: pretty(g.target, g.ctx),
    observation: describe(g),
  }));
  if (hasGoals(goals)) {
    return { done: false, goals, term: null, step };
  }
  new Kernel(decls, steps).check(state.term, target, []);
  return { done: true, goals: [], term: pretty(state.term), step };
}

interface Scope {
  name: string;
  namespace: string;
  variables: Context;
}
function generalize(
  params: Context,
  type: Expr,
  value: Expr,
  variables: Context,
) {
  function close(l: Local) {
    type = pi(l, type);
    value = lam(l, value);
  }
  for (let i = params.length - 1; i >= 0; i--) close(params[i]);
  for (let i = variables.length - 1; i >= 0; i--) {
    const l = variables[i];
    if (occurs(type, l.variable) || occurs(value, l.variable)) close(l);
  }
  return { type, value };
}

function command(
  tokens: Token[],
  decls: Map<string, Declaration>,
  scopes: Scope[],
  result: CheckResult,
  steps: number,
) {
  const p = new Parser(tokens);
  const start = p.take(),
    op = start.text;
  const scope = scopes.at(-1)!;
  const k = new Kernel(decls, steps);
  const e = new Elaborator(k, scope.namespace);
  const qualify = (name: string) =>
    scope.namespace ? scope.namespace + "." + name : name;
  const ctx = scope.variables;
  if (op === "import") {
    if (!p.eat("Init"))
      fail("Use the Lean compiler for external imports", p.at);
    p.finish();
    return;
  }
  if (op === "section" || op === "namespace") {
    const name = op === "section" && p.done ? "" : p.name().text;
    p.finish();
    scopes.push({
      name,
      namespace: op === "namespace" ? qualify(name) : scope.namespace,
      variables: ctx,
    });
    return;
  }
  if (op === "end") {
    if (scopes.length === 1) fail("No open section or namespace", start);
    if (!p.done) p.expect(scope.name);
    p.finish();
    scopes.pop();
    return;
  }
  if (op === "variable") {
    const params = e.parameters(p.binders("decl"), ctx);
    if (!params.length) fail("Expected variable declarations", p.at);
    p.finish();
    scope.variables = [...ctx, ...params];
    return;
  }
  if (op === "#check" || op === "#reduce" || op === "#eval") {
    const term = e.term(p.complete(), ctx);
    const type = k.infer(term, ctx);
    if (op === "#check")
      result.output.push(pretty(term, ctx) + " : " + pretty(type, ctx));
    else {
      const n = k.normalize(term);
      if (
        op === "#eval" &&
        n.kind !== "nat" &&
        !(n.kind === "const" && ["true", "false"].includes(n.name))
      )
        fail("#eval expects a closed Nat or Bool expression", start);
      result.output.push(pretty(n, ctx));
    }
    return;
  }
  if (op === "#print") {
    const t = p.name();
    p.finish();
    const term = e.term({ kind: "name", at: t, explicit: true }, ctx);
    if (term.kind !== "const") fail("Expected a declaration name", t);
    const d = k.lookup(term.name);
    result.output.push(
      d.kind +
        " " +
        term.name +
        " : " +
        pretty(d.type) +
        (d.value ? " := " + pretty(d.value) : ""),
    );
    return;
  }
  if (op !== "def" && op !== "abbrev" && op !== "theorem" && op !== "example")
    fail("Unsupported command '" + op + "'", start);
  const id = op === "example" ? null : p.name();
  const name = id ? qualify(id.text) : null;
  if (name && (decls.has(name) || builtin(name)))
    fail("Duplicate declaration '" + name + "'", id!);
  const params = e.parameters(p.binders("decl"), ctx);
  const context = [...ctx, ...params];
  const signature = p.eat(":") ? e.type(p.term(), context) : undefined;
  if (op === "theorem" && !signature)
    fail("Expected a theorem statement", p.at);
  if (op === "theorem" && signature && k.universe(signature, context) !== 0)
    fail("Expected a proposition for theorem '" + name + "'", start);
  p.expect(":=");
  let proofContext = context;
  if (op === "theorem" && signature) {
    // Section variables in the statement and their dependencies are in scope.
    // A proof alone cannot introduce extra hypotheses into a theorem.
    let statement = params.reduceRight<Expr>((t, l) => pi(l, t), signature);
    const used: Local[] = [];
    for (let i = ctx.length - 1; i >= 0; i--) {
      const l = ctx[i];
      if (occurs(statement, l.variable)) {
        used.unshift(l);
        statement = pi(l, statement);
      }
    }
    proofContext = [...used, ...params];
  }
  const body = e.term(p.complete(), proofContext, signature);
  const { type, value } = generalize(
    params,
    signature ?? k.infer(body, context),
    body,
    ctx,
  );
  // Check the fully closed declaration again, with no elaboration context.
  k.universe(type, []);
  k.check(value, type, []);
  const entry = {
    kind: op,
    name,
    type: pretty(type),
    line: start.line,
    column: start.column,
  } as const;
  if (name)
    decls.set(name, {
      type,
      value,
      kind: op === "theorem" ? "theorem" : "def",
    });
  result.declarations.push(entry);
}

function diagnostic(error: unknown, at?: Position): Diagnostic {
  if (error instanceof LeanError) return error.diagnostic();
  if (error instanceof RangeError)
    return new LeanError(
      "Expression exceeds the nesting limit",
      at,
    ).diagnostic();
  throw error;
}

let library: Map<string, Declaration> | undefined;
function standardLibrary() {
  if (library) return library;
  const decls = new Map<string, Declaration>();
  const result: CheckResult = {
    ok: false,
    declarations: [],
    output: [],
    diagnostics: [],
  };
  const scopes = [{ name: "", namespace: "", variables: [] }];
  for (const tokens of commandGroups(tokenize(arithmetic))) {
    command(tokens, decls, scopes, result, 250_000);
  }
  library = decls;
  return decls;
}

/** A reusable environment. Only a fully successful submission extends it. */
export class Lean {
  #declarations = standardLibrary();
  readonly #steps: number;
  constructor(options: LeanOptions = {}) {
    this.#steps = options.maxSteps ?? 250_000;
    if (!Number.isSafeInteger(this.#steps) || this.#steps <= 0)
      throw new RangeError("maxSteps must be a positive integer");
  }
  check(source: string): CheckResult {
    const result: CheckResult = {
      ok: false,
      declarations: [],
      output: [],
      diagnostics: [],
    };
    const decls = new Map(this.#declarations);
    const scopes: Scope[] = [{ name: "", namespace: "", variables: [] }];
    let commands: Token[][];
    try {
      commands = commandGroups(tokenize(source));
    } catch (error) {
      result.diagnostics.push(diagnostic(error));
      return result;
    }
    for (const tokens of commands) {
      try {
        located(tokens[0], () =>
          command(tokens, decls, scopes, result, this.#steps),
        );
      } catch (error) {
        result.diagnostics.push(diagnostic(error, tokens[0]));
      }
    }
    result.ok = result.diagnostics.length === 0;
    if (result.ok) this.#declarations = decls;
    return result;
  }
  infer(expression: string): string {
    const k = new Kernel(this.#declarations, this.#steps);
    return pretty(
      k.infer(new Elaborator(k).term(parseTerm(expression), []), []),
    );
  }
  evaluate(expression: string): string {
    const k = new Kernel(this.#declarations, this.#steps);
    return pretty(
      k.normalize(new Elaborator(k).term(parseTerm(expression), [])),
    );
  }
  isDefEq(left: string, right: string): boolean {
    const k = new Kernel(this.#declarations, this.#steps),
      e = new Elaborator(k);
    const a = e.term(parseTerm(left), []),
      b = e.term(parseTerm(right), []);
    return k.equal(k.infer(a, []), k.infer(b, []), []) && k.equal(a, b, []);
  }
  proof(statement: string): ProofState {
    const k = new Kernel(this.#declarations, this.#steps);
    const type = new Elaborator(k).type(parseTerm(statement), []);
    return snapshot(this.#declarations, this.#steps, type, initial([], type));
  }
}

export function check(source: string, options?: LeanOptions): CheckResult {
  return new Lean(options).check(source);
}
