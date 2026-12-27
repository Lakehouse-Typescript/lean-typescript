export interface Position {
  /** One-based source line. */
  line: number;
  /** One-based Unicode character column. */
  column: number;
}
export interface Diagnostic extends Position {
  severity: "error" | "warning" | "info";
  message: string;
}

export class LeanError extends Error {
  constructor(
    message: string,
    readonly position?: Position,
  ) {
    super(message);
    this.name = "LeanError";
  }
  diagnostic(): Diagnostic {
    return {
      severity: "error",
      message: this.message,
      line: this.position?.line ?? 1,
      column: this.position?.column ?? 1,
    };
  }
}

export function fail(message: string, at?: Position): never {
  throw new LeanError(message, at);
}
export function located<T>(at: Position, run: () => T): T {
  try {
    return run();
  } catch (error) {
    if (error instanceof LeanError && !error.position) fail(error.message, at);
    throw error;
  }
}
