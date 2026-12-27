import { fail, type Position } from "./errors.js";
import { infix } from "./expr.js";

export interface Token extends Position {
  text: string;
}
const identifier = /[\p{L}_][\p{L}\p{M}\p{N}_'?]*(?:!(?!=))?/uy;
const tokenPattern =
  /#[a-z]+|[\p{L}_][\p{L}\p{M}\p{N}_'?]*(?:!(?!=))?(?:\.[\p{L}_][\p{L}\p{M}\p{N}_'?]*(?:!(?!=))?)*|[0-9]+|\/\\|\\\/|<;>|<->|<=|>=|:=|=>|->|<-|!=|==|&&|\|\||[(){}⟨⟩\[\],.:;@|+\-*/%^=!<>≤≥∀∃λ↔→←¬∧∨≠·∘]/uy;

export function tokenize(source: string): Token[] {
  const out: Token[] = [];
  let index = 0,
    line = 1,
    column = 1;
  function advance(chunk: string) {
    for (const ch of chunk) {
      if (ch === "\n") {
        line++;
        column = 1;
      } else column++;
    }
    index += chunk.length;
  }
  while (index < source.length) {
    const ch = source[index];
    if (/\s/u.test(ch)) {
      advance(ch);
      continue;
    }
    if (source.startsWith("--", index)) {
      const end = source.indexOf("\n", index);
      advance(source.slice(index, end === -1 ? undefined : end));
      continue;
    }
    if (source.startsWith("/-", index)) {
      const at = { line, column };
      let depth = 1;
      advance("/-");
      while (index < source.length && depth) {
        if (source.startsWith("/-", index)) {
          depth++;
          advance("/-");
        } else if (source.startsWith("-/", index)) {
          depth--;
          advance("-/");
        } else advance(String.fromCodePoint(source.codePointAt(index)!));
      }
      if (depth) fail("Unclosed block comment", at);
      continue;
    }
    tokenPattern.lastIndex = index;
    const text = tokenPattern.exec(source)?.[0];
    if (!text)
      fail(
        "Unexpected character '" +
          String.fromCodePoint(source.codePointAt(index)!) +
          "'",
        { line, column },
      );
    out.push({ text, line, column });
    advance(text);
  }
  return out;
}

export type Syntax =
  | { kind: "name"; at: Token; explicit: boolean }
  | { kind: "sort"; at: Token; level: number }
  | { kind: "nat"; at: Token; value: bigint }
  | { kind: "app"; at: Token; fn: Syntax; args: Syntax[] }
  | { kind: "op"; at: Token; op: string; args: Syntax[] }
  | { kind: "ann"; at: Token; expr: Syntax; type: Syntax }
  | {
      kind: "lam" | "pi" | "exists";
      at: Token;
      binders: Binder[];
      body: Syntax;
    }
  | {
      kind: "let";
      at: Token;
      name: Token;
      type: Syntax | undefined;
      value: Syntax;
      body: Syntax;
    }
  | { kind: "tuple"; at: Token; items: Syntax[] }
  | { kind: "by"; at: Token; tokens: Token[] };

export interface Binder {
  names: Token[];
  domain?: Syntax;
  implicit: boolean;
}

const ops = new Map<string, number>(
  Object.values(infix).map(([s, p]) => [s, p]),
);
ops.set("≠", 50);
ops.set("!=", 50);
ops.set(">", 50);
ops.set("≥", 50);
ops.set("→", 25);
const aliases = new Map([
  ["/\\", "∧"],
  ["\\/", "∨"],
  ["->", "→"],
  ["<->", "↔"],
  ["<=", "≤"],
  [">=", "≥"],
  ["<-", "←"],
]);
const commands = new Set([
  "def",
  "abbrev",
  "theorem",
  "example",
  "variable",
  "section",
  "end",
  "namespace",
  "import",
  "axiom",
]);
const reserved = new Set([
  ...commands,
  "in",
  "fun",
  "by",
  "let",
  "have",
  "forall",
  "if",
  "then",
  "else",
  "with",
  "where",
  "match",
  "do",
  "sorry",
  "admit",
  "Prop",
  "Type",
  "Sort",
  "partial",
  "unsafe",
  "inductive",
  "structure",
  "class",
  "instance",
  "open",
  "set_option",
  "universe",
]);
const closers = new Set([")", "}", "]", "⟩"]);
const openers = new Set(["(", "{", "[", "⟨"]);
export function commandGroups(tokens: Token[]): Token[][] {
  const groups: Token[][] = [];
  let group: Token[] = [];
  for (const t of tokens) {
    if (group.length && (t.text.startsWith("#") || commands.has(t.text))) {
      groups.push(group);
      group = [];
    }
    group.push(t);
  }
  if (group.length) groups.push(group);
  return groups;
}
export function isName(text: string) {
  identifier.lastIndex = 0;
  return identifier.test(text) && !reserved.has(text);
}

export class Parser {
  index = 0;
  constructor(
    readonly tokens: Token[],
    readonly origin?: Token,
  ) {}
  get done() {
    return this.index >= this.tokens.length;
  }
  get at(): Token {
    const last = this.tokens.at(-1) ?? this.origin;
    return (
      this.tokens[this.index] ?? {
        text: "",
        line: last?.line ?? 1,
        column: last ? last.column + [...last.text].length : 1,
      }
    );
  }
  peek(n = 0): string {
    return this.tokens[this.index + n]?.text ?? "";
  }
  take(): Token {
    if (this.done) fail("Unexpected end of input", this.at);
    return this.tokens[this.index++];
  }
  eat(text: string): boolean {
    if (this.peek() !== text) return false;
    this.index++;
    return true;
  }
  expect(text: string) {
    if (!this.eat(text))
      fail(
        "Expected '" + text + "', got " + (this.peek() || "end of input"),
        this.at,
      );
  }
  finish() {
    if (!this.done) fail("Unexpected token '" + this.peek() + "'", this.at);
  }
  name(): Token {
    if (!isName(this.peek())) fail("Expected an identifier", this.at);
    return this.take();
  }
  rest(): Token[] {
    const result = this.tokens.slice(this.index);
    this.index = this.tokens.length;
    return result;
  }

  // Return a balanced slice, leaving the separating token to the caller.
  until(stop: (t: Token, i: number) => boolean): Token[] {
    const start = this.index;
    let depth = 0;
    while (!this.done) {
      const t = this.at;
      if (depth === 0 && (closers.has(t.text) || stop(t, this.index))) break;
      if (openers.has(t.text)) depth++;
      if (closers.has(t.text)) depth--;
      this.index++;
    }
    return this.tokens.slice(start, this.index);
  }

  binders(mode: "decl" | "lam" | "quantifier"): Binder[] {
    const out: Binder[] = [];
    while (!this.done) {
      const grouped = this.peek() === "(" || this.peek() === "{";
      if (!grouped && (mode === "decl" || !isName(this.peek()))) break;
      const implicit = grouped && this.peek() === "{";
      if (grouped) this.take();
      const names = [this.name()];
      while (isName(this.peek())) names.push(this.take());
      const binder: Binder = { names, implicit };
      if (this.eat(":")) binder.domain = this.term();
      else if (mode === "decl") fail("Expected a binder type", this.at);
      if (grouped) this.expect(implicit ? "}" : ")");
      out.push(binder);
      if (!grouped && binder.domain) break;
    }
    if (mode !== "decl" && !out.length) fail("Expected a binder", this.at);
    return out;
  }

  complete(): Syntax {
    const e = this.term();
    this.finish();
    return e;
  }

  private atomStart(): boolean {
    const t = this.peek();
    return (
      isName(t) ||
      /^\d/.test(t) ||
      ["(", "⟨", "@", "Type", "Sort", "Prop", "by", "sorry", "admit"].includes(
        t,
      )
    );
  }
  term(min = 0): Syntax {
    let lhs = this.prefix();
    while (!this.done) {
      const at = this.at,
        op = aliases.get(at.text) ?? at.text;
      if (op === ".") {
        this.take();
        const field = this.take();
        lhs = { kind: "op", at: field, op: "." + field.text, args: [lhs] };
        continue;
      }
      if (min <= 100 && this.atomStart()) {
        const args: Syntax[] = [];
        while (this.atomStart()) args.push(this.term(101));
        lhs = { kind: "app", at: lhs.at, fn: lhs, args };
        continue;
      }
      const prec = ops.get(op);
      if (prec === undefined || prec < min) break;
      this.take();
      const rhs = this.term(prec + (["∧", "∨", "→", "^"].includes(op) ? 0 : 1));
      const next = this.peek();
      if (
        (prec === 50 || op === "↔") &&
        ops.get(aliases.get(next) ?? next) === prec
      )
        fail(
          "Use parentheses to group nested comparisons or equivalences",
          this.at,
        );
      lhs = { kind: "op", at, op, args: [lhs, rhs] };
    }
    return lhs;
  }

  private prefix(): Syntax {
    const at = this.take(),
      t = at.text;
    if (/^\d/.test(t)) {
      if (t.length > 100_000) fail("Natural number exceeds the size limit", at);
      return { kind: "nat", at, value: BigInt(t) };
    }
    if (t === "Type" || t === "Sort" || t === "Prop") {
      let level = t === "Type" ? 1 : 0;
      if (t !== "Prop" && /^\d/.test(this.peek()))
        level += Number(this.take().text);
      else if (t === "Sort")
        fail("Expected a numerical universe level", this.at);
      if (level > 1_000_000) fail("Universe level exceeds the size limit", at);
      return { kind: "sort", at, level };
    }
    if (t === "(") {
      const expr = this.term();
      const type = this.eat(":") ? this.term() : undefined;
      this.expect(")");
      if (type && expr.kind === "name" && ["→", "->"].includes(this.peek())) {
        this.take();
        return {
          kind: "pi",
          at,
          binders: [{ names: [expr.at], domain: type, implicit: false }],
          body: this.term(25),
        };
      }
      return type ? { kind: "ann", expr, at, type } : expr;
    }
    if (t === "⟨") {
      const items = [this.term()];
      while (this.eat(",")) items.push(this.term());
      this.expect("⟩");
      return { kind: "tuple", at, items };
    }
    if (t === "¬" || t === "!")
      return { kind: "op", op: t, at, args: [this.term(40)] };
    if (["fun", "λ", "∀", "forall", "∃"].includes(t)) {
      const kind =
        t === "fun" || t === "λ" ? "lam" : t === "∃" ? "exists" : "pi";
      const binders = this.binders(kind === "lam" ? "lam" : "quantifier");
      this.expect(kind === "lam" ? "=>" : ",");
      return { kind, at, binders, body: this.term() };
    }
    if (t === "let" || t === "have") {
      const name = this.name();
      const type = this.eat(":") ? this.term() : undefined;
      this.expect(":=");
      const start = this.at;
      const tokens = this.until(
        (tok) =>
          tok.text === ";" ||
          (tok.line > start.line && tok.column <= at.column),
      );
      const value = new Parser(tokens, start).complete();
      this.eat(";");
      return { kind: "let", at, name, type, value, body: this.term() };
    }
    if (t === "if") {
      const condition = this.term();
      this.expect("then");
      const yes = this.term();
      this.expect("else");
      return { kind: "op", op: "if", at, args: [condition, yes, this.term()] };
    }
    if (t === "by")
      return { kind: "by", at, tokens: this.until((tok) => tok.text === ",") };
    if (t === "@") return { kind: "name", at: this.name(), explicit: true };
    if (isName(t) || t === "sorry" || t === "admit")
      return { kind: "name", at, explicit: false };
    fail("Expected a term, got '" + t + "'", at);
  }
}

export function parseTerm(text: string): Syntax {
  return new Parser(tokenize(text)).complete();
}
