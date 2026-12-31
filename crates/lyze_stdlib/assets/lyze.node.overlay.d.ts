declare type BufferEncoding =
  | "ascii"
  | "utf8"
  | "utf-8"
  | "utf16le"
  | "utf-16le"
  | "ucs2"
  | "ucs-2"
  | "base64"
  | "base64url"
  | "latin1"
  | "binary"
  | "hex";

declare interface Buffer extends Uint8Array {
  length: number;
  toString(encoding?: BufferEncoding | string, start?: number, end?: number): string;
  subarray(start?: number, end?: number): Buffer;
  slice(start?: number, end?: number): Buffer;
  equals(otherBuffer: Uint8Array): boolean;
  compare(target: Uint8Array, targetStart?: number, targetEnd?: number, sourceStart?: number, sourceEnd?: number): number;
  copy(target: Uint8Array, targetStart?: number, sourceStart?: number, sourceEnd?: number): number;
  write(string: string, encoding?: BufferEncoding | string): number;
  toJSON(): { type: "Buffer"; data: number[] };
}

declare interface BufferConstructor {
  /** Allocates a new Buffer containing the given string, array, or ArrayBuffer. See https://nodejs.org/api/buffer.html#static-method-bufferfromstring-encoding */
  from(data: string | Uint8Array | ArrayBuffer | ArrayLike<number>, encoding?: BufferEncoding | string): Buffer;
  /** Allocates a new Buffer of size bytes. See https://nodejs.org/api/buffer.html#static-method-bufferallocsize-fill-encoding */
  alloc(size: number, fill?: string | Uint8Array | number, encoding?: BufferEncoding | string): Buffer;
  /** Allocates a new uninitialized Buffer of size bytes. See https://nodejs.org/api/buffer.html#static-method-bufferallocunsafesize */
  allocUnsafe(size: number): Buffer;
  /** Allocates a new non-pooled Buffer of size bytes. See https://nodejs.org/api/buffer.html#static-method-bufferallocunsafeslowsize */
  allocUnsafeSlow(size: number): Buffer;
  /** Returns a new Buffer which is the result of concatenating all the Buffer instances in the list together. See https://nodejs.org/api/buffer.html#static-method-bufferconcatlist-totallength */
  concat(list: Uint8Array[], totalLength?: number): Buffer;
  /** Returns the byte length of a string when encoded using encoding. See https://nodejs.org/api/buffer.html#static-method-bufferbytelengthstring-encoding */
  byteLength(string: string | Uint8Array | ArrayBuffer, encoding?: BufferEncoding | string): number;
  /** Returns true if encoding is the name of a supported character encoding. See https://nodejs.org/api/buffer.html#static-method-bufferisencodingencoding */
  isEncoding(encoding: string): boolean;
  /** Returns true if obj is a Buffer. See https://nodejs.org/api/buffer.html#static-method-bufferisbufferobj */
  isBuffer(obj: unknown): obj is Buffer;
  /** Compares buf1 to buf2. See https://nodejs.org/api/buffer.html#static-method-buffercomparebuf1-buf2 */
  compare(buf1: Uint8Array, buf2: Uint8Array): number;
}

declare module "node:fs" {
  /** Asynchronously reads the entire contents of a file. See https://nodejs.org/api/fs.html#fsreadfilepath-options-callback */
  function readFile(
    path: string | URL | Buffer | Uint8Array | number,
    encoding: BufferEncoding,
    callback: (err: Error | null, data: string) => void
  ): void;
  function readFile(
    path: string | URL | Buffer | Uint8Array | number,
    options: { encoding: BufferEncoding; flag?: string; signal?: AbortSignal },
    callback: (err: Error | null, data: string) => void
  ): void;
  function readFile(
    path: string | URL | Buffer | Uint8Array | number,
    options: { encoding?: null | undefined; flag?: string; signal?: AbortSignal } | undefined | null,
    callback: (err: Error | null, data: Buffer) => void
  ): void;
  function readFile(
    path: string | URL | Buffer | Uint8Array | number,
    callback: (err: Error | null, data: Buffer) => void
  ): void;
  /** Synchronously reads the entire contents of a file. See https://nodejs.org/api/fs.html#fsreadfilesyncpath-options */
  function readFileSync(
    path: string | URL | Buffer | Uint8Array | number,
    encoding: BufferEncoding
  ): string;
  function readFileSync(
    path: string | URL | Buffer | Uint8Array | number,
    options: { encoding: BufferEncoding; flag?: string }
  ): string;
  function readFileSync(
    path: string | URL | Buffer | Uint8Array | number,
    options?: { encoding?: null | undefined; flag?: string } | BufferEncoding | null
  ): Buffer | string;
}

declare module "node:fs/promises" {
  /** Asynchronously reads the entire contents of a file. See https://nodejs.org/api/fs.html#fspromisesreadfilepath-options */
  function readFile(
    path: string | URL | Buffer | Uint8Array,
    encoding: BufferEncoding
  ): Promise<string>;
  function readFile(
    path: string | URL | Buffer | Uint8Array,
    options: { encoding: BufferEncoding; flag?: string; signal?: AbortSignal }
  ): Promise<string>;
  function readFile(
    path: string | URL | Buffer | Uint8Array,
    options?: { encoding?: null | undefined; flag?: string; signal?: AbortSignal } | null
  ): Promise<Buffer>;
}

declare module "node:http" {
  /** Returns a new instance of http.Server. See https://nodejs.org/api/http.html#httpcreateserveroptions-requestlistener */
  function createServer(
    requestListener?: (req: IncomingMessage, res: ServerResponse) => void
  ): Server;
  function createServer(
    options: Record<string, unknown>,
    requestListener?: (req: IncomingMessage, res: ServerResponse) => void
  ): Server;
}

declare module "node:https" {
  /** Returns a new instance of https.Server. See https://nodejs.org/api/https.html#httpscreateserveroptions-requestlistener */
  function createServer(
    requestListener?: (req: IncomingMessage, res: ServerResponse) => void
  ): Server;
  function createServer(
    options: Record<string, unknown>,
    requestListener?: (req: IncomingMessage, res: ServerResponse) => void
  ): Server;
}

declare module "node:assert" {
  /** Tests if value is truthy. See https://nodejs.org/api/assert.html#assertvalue-message */
  function ok(value: unknown, message?: string | Error): asserts value;
  /** Tests strict equality between the actual and expected parameters. See https://nodejs.org/api/assert.html#assertstrictequalactual-expected-message */
  function strictEqual(actual: unknown, expected: unknown, message?: string | Error): void;
  /** Tests for deep strict equality between the actual and expected parameters. See https://nodejs.org/api/assert.html#assertdeepstrictequalactual-expected-message */
  function deepStrictEqual(actual: unknown, expected: unknown, message?: string | Error): void;
  /** Expects the function fn to throw an error. See https://nodejs.org/api/assert.html#assertthrowsfn-error-message */
  function throws(fn: () => unknown, error?: unknown, message?: string | Error): void;
  /** Awaits the asyncFn promise and expects it to be rejected. See https://nodejs.org/api/assert.html#assertrejectsasyncfn-error-message */
  function rejects(asyncFn: (() => Promise<unknown>) | Promise<unknown>, error?: unknown, message?: string | Error): Promise<void>;
  /** Throws AssertionError with the provided error message. See https://nodejs.org/api/assert.html#assertfailmessage */
  function fail(message?: string | Error): never;
}

declare module "node:assert/strict" {
  export * from "node:assert";
  /** Tests if value is truthy. See https://nodejs.org/api/assert.html#assertvalue-message */
  function ok(value: unknown, message?: string | Error): asserts value;
  /** Tests strict equality between the actual and expected parameters. See https://nodejs.org/api/assert.html#assertstrictequalactual-expected-message */
  function strictEqual(actual: unknown, expected: unknown, message?: string | Error): void;
  /** Tests for deep strict equality between the actual and expected parameters. See https://nodejs.org/api/assert.html#assertdeepstrictequalactual-expected-message */
  function deepStrictEqual(actual: unknown, expected: unknown, message?: string | Error): void;
  /** Expects the function fn to throw an error. See https://nodejs.org/api/assert.html#assertthrowsfn-error-message */
  function throws(fn: () => unknown, error?: unknown, message?: string | Error): void;
  /** Awaits the asyncFn promise and expects it to be rejected. See https://nodejs.org/api/assert.html#assertrejectsasyncfn-error-message */
  function rejects(asyncFn: (() => Promise<unknown>) | Promise<unknown>, error?: unknown, message?: string | Error): Promise<void>;
  /** Throws AssertionError with the provided error message. See https://nodejs.org/api/assert.html#assertfailmessage */
  function fail(message?: string | Error): never;
}

declare module "node:stream/promises" {
  /** Pipes between streams forwarding errors and properly cleaning up. See https://nodejs.org/api/stream.html#streampipelinesource-transforms-destination-options */
  function pipeline(...streams: unknown[]): Promise<void>;
  /** Resolves when a stream is no longer readable, writable or has experienced an error or a premature close event. See https://nodejs.org/api/stream.html#streamfinishedstream-options */
  function finished(stream: unknown, options?: Record<string, unknown>): Promise<void>;
}

declare module "node:timers/promises" {
  /** Resolves after delay milliseconds. See https://nodejs.org/api/timers.html#timerspromisessettimeoutdelay-value-options */
  function setTimeout(delay?: number, value?: unknown, options?: { ref?: boolean; signal?: AbortSignal }): Promise<unknown>;
  /** Resolves after an immediate turn. See https://nodejs.org/api/timers.html#timerspromisessetimmediatevalue-options */
  function setImmediate(value?: unknown, options?: { ref?: boolean; signal?: AbortSignal }): Promise<unknown>;
  /** Returns an async iterator that generates values in an interval of delay ms. See https://nodejs.org/api/timers.html#timerspromisessetintervaldelay-value-options */
  function setInterval(delay?: number, value?: unknown, options?: { ref?: boolean; signal?: AbortSignal }): AsyncIterable<unknown>;
}

declare module "node:util" {
  /** Takes a function following the common error-first callback style and returns a version that returns promises. See https://nodejs.org/api/util.html#utilpromisifyoriginal */
  function promisify(fn: (...args: any[]) => unknown): (...args: any[]) => Promise<any>;
  /** Provides a higher level API for command-line argument parsing. See https://nodejs.org/api/util.html#utilparseargsconfig */
  function parseArgs(config?: {
    args?: string[];
    options?: Record<string, { type: "boolean" | "string"; multiple?: boolean; short?: string; default?: unknown }>;
    strict?: boolean;
    allowPositionals?: boolean;
    allowNegative?: boolean;
    tokens?: boolean;
  }): { values: Record<string, unknown>; positionals: string[]; tokens?: unknown[] };
  /** Returns a formatted string using the first argument as a printf-like format string. See https://nodejs.org/api/util.html#utilformatformat-args */
  function format(format?: unknown, ...args: unknown[]): string;
  /** Returns a string representation of object that is intended for debugging. See https://nodejs.org/api/util.html#utilinspectobject-options */
  function inspect(object: unknown, options?: unknown): string;
}

declare module "node:test" {
  /** Declares a test case. See https://nodejs.org/api/test.html#testname-options-fn */
  function test(name?: string, fn?: (t: unknown) => unknown): Promise<void>;
  function describe(name?: string, fn?: () => unknown): Promise<void>;
  function it(name?: string, fn?: (t: unknown) => unknown): Promise<void>;
  function before(fn?: () => unknown): void;
  function after(fn?: () => unknown): void;
  function beforeEach(fn?: () => unknown): void;
  function afterEach(fn?: () => unknown): void;
}

declare module "node:sys" {
  export * from "node:util";
}

declare module "node:_http_agent" {
  export * from "node:http";
}

declare module "node:_http_client" {
  export * from "node:http";
}

declare module "node:_http_common" {
  export const CRLF: string;
}

declare module "node:_http_incoming" {
  export * from "node:http";
}

declare module "node:_http_outgoing" {
  export * from "node:http";
}

declare module "node:_http_server" {
  export * from "node:http";
}

declare module "node:_tls_common" {
  export * from "node:tls";
}

declare module "node:_tls_wrap" {
  export * from "node:tls";
}

declare interface EventEmitter {
  /** Synchronously calls each of the listeners registered for the event named eventName. See https://nodejs.org/api/events.html#emitteremiteventname-args */
  emit(eventName: string | symbol, ...args: unknown[]): boolean;
  /** Adds the listener function to the end of the listeners array for the event named eventName. See https://nodejs.org/api/events.html#emitteroneventname-listener */
  on(eventName: string | symbol, listener: (...args: any[]) => void): this;
  /** Adds a one-time listener function for the event named eventName. See https://nodejs.org/api/events.html#emitteronceeventname-listener */
  once(eventName: string | symbol, listener: (...args: any[]) => void): this;
  /** Removes the specified listener from the listener array for the event named eventName. See https://nodejs.org/api/events.html#emitteroffeventname-listener */
  off(eventName: string | symbol, listener: (...args: any[]) => void): this;
}

declare module "node:events" {
  class EventEmitter {
    static EventEmitter: typeof EventEmitter;
    static defaultMaxListeners: number;
    static once(emitter: EventEmitter, eventName: string | symbol, options?: Record<string, unknown>): Promise<any[]>;
    static on(emitter: EventEmitter, eventName: string | symbol, options?: Record<string, unknown>): AsyncIterableIterator<any[]>;
    static listenerCount(emitter: EventEmitter, eventName: string | symbol): number;
    static getEventListeners(emitter: EventEmitter, eventName: string | symbol): Function[];
    static setMaxListeners(n?: number, ...eventTargets: unknown[]): void;
    emit(eventName: string | symbol, ...args: unknown[]): boolean;
    on(eventName: string | symbol, listener: (...args: any[]) => void): this;
    once(eventName: string | symbol, listener: (...args: any[]) => void): this;
    off(eventName: string | symbol, listener: (...args: any[]) => void): this;
    addListener(eventName: string | symbol, listener: (...args: any[]) => void): this;
    removeListener(eventName: string | symbol, listener: (...args: any[]) => void): this;
    removeAllListeners(eventName?: string | symbol): this;
    listenerCount(eventName: string | symbol): number;
    setMaxListeners(n: number): this;
    getMaxListeners(): number;
    eventNames(): (string | symbol)[];
    listeners(eventName: string | symbol): Function[];
    rawListeners(eventName: string | symbol): Function[];
  }
}

declare module "node:vm" {
  interface Context {
    [name: string]: any;
  }
  function createContext(contextObject?: Record<string, any>, options?: Record<string, any>): Context;
}

declare module "node:timers" {
  /** Schedules execution of a one-time callback after delay milliseconds. See https://nodejs.org/api/timers.html#settimeoutcallback-delay-args */
  function setTimeout(callback: (...args: any[]) => void, delay?: number, ...args: any[]): any;
  /** Cancels a Timeout object created by setTimeout(). See https://nodejs.org/api/timers.html#cleartimeouttimeout */
  function clearTimeout(timeout?: any): void;
  /** Schedules repeated execution of callback every delay milliseconds. See https://nodejs.org/api/timers.html#setintervalcallback-delay-args */
  function setInterval(callback: (...args: any[]) => void, delay?: number, ...args: any[]): any;
  /** Cancels a Timeout object created by setInterval(). See https://nodejs.org/api/timers.html#clearintervaltimeout */
  function clearInterval(timeout?: any): void;
  /** Schedules the immediate execution of the callback. See https://nodejs.org/api/timers.html#setimmediatecallback-args */
  function setImmediate(callback: (...args: any[]) => void, ...args: any[]): any;
  /** Cancels an Immediate object created by setImmediate(). See https://nodejs.org/api/timers.html#clearimmediateimmediate */
  function clearImmediate(immediate?: any): void;
}

declare module "node:buffer" {
  const Buffer: BufferConstructor;
  function btoa(input: string): string;
  function atob(input: string): string;
}

declare module "node:events" {
  class EventEmitter {
    static EventEmitter: typeof EventEmitter;
    static defaultMaxListeners: number;
    static captureRejectionSymbol: symbol;
    static captureRejections: boolean;
    static errorMonitor: symbol;
    static usingDomains: boolean;
    static init: () => void;
    static addAbortListener(signal: AbortSignal, resource: (event: Event) => void): { dispose(): void };
    static getMaxListeners(emitter: EventEmitter | EventTarget): number;
    static once(emitter: EventEmitter, eventName: string | symbol, options?: Record<string, unknown>): Promise<any[]>;
    static on(emitter: EventEmitter, eventName: string | symbol, options?: Record<string, unknown>): AsyncIterableIterator<any[]>;
    static listenerCount(emitter: EventEmitter, eventName: string | symbol): number;
    static getEventListeners(emitter: EventEmitter, eventName: string | symbol): Function[];
    static setMaxListeners(n?: number, ...eventTargets: unknown[]): void;
  }
  const captureRejectionSymbol: symbol;
  const captureRejections: boolean;
  const errorMonitor: symbol;
  const usingDomains: boolean;
  const init: () => void;
  function addAbortListener(signal: AbortSignal, resource: (event: Event) => void): { dispose(): void };
  function getMaxListeners(emitter: EventEmitter | EventTarget): number;
  class EventEmitterAsyncResource extends EventEmitter {}
}

declare module "node:cluster" {
  const isWorker: boolean;
  const isMaster: boolean;
  const isPrimary: boolean;
  const workers: Record<string, any>;
  const settings: Record<string, any>;
  const SCHED_NONE: number;
  const SCHED_RR: number;
  let schedulingPolicy: number;
  function setupPrimary(settings?: Record<string, any>): void;
  function setupMaster(settings?: Record<string, any>): void;
  function fork(env?: Record<string, any>): any;
  function disconnect(callback?: () => void): void;
}

declare module "node:vm" {
  function createScript(code: string, options?: Record<string, any>): any;
}

declare module "node:net" {
  const Stream: any;
}

declare module "node:tls" {
  const SecureContext: any;
}

declare module "node:url" {
  const Url: any;
}
