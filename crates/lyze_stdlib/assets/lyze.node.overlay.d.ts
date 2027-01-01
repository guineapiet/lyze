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

declare module "node:_http_agent" {
  function hasPendingRead(...args: any[]): any;
}
declare module "node:_http_common" {
  const chunkExpression: any;
  const continueExpression: any;
  function freeParser(...args: any[]): any;
  const methods: any;
  const parsers: any;
  const kIncomingMessage: symbol;
  function HTTPParser(...args: any[]): any;
  function isLenient(...args: any[]): any;
  function calculateLenientFlags(...args: any[]): any;
  function prepareError(...args: any[]): any;
  const kSkipPendingData: symbol;
}
declare module "node:_http_incoming" {
  const kDetachAbortSignal: symbol;
  const kHeadersCount: symbol;
  function asciiEqualIgnoreCase(...args: any[]): any;
  function getRawHeader(...args: any[]): any;
  function readStart(...args: any[]): any;
  function readStop(...args: any[]): any;
}
declare module "node:_http_outgoing" {
  const kHighWaterMark: symbol;
  const kUniqueHeaders: symbol;
  function parseUniqueHeadersOption(...args: any[]): any;
  function isValidHeaderName(...args: any[]): any;
  function isValidHeaderValue(...args: any[]): any;
}
declare module "node:_http_server" {
  function setupConnectionsTracking(...args: any[]): any;
  function storeHTTPOptions(...args: any[]): any;
  const kServerResponse: symbol;
  function httpServerPreClose(...args: any[]): any;
  const kConnectionsCheckingInterval: symbol;
}
declare module "node:_tls_common" {
  function translatePeerCertificate(...args: any[]): any;
}
declare module "node:buffer" {
  function isLatin1(...args: any[]): any;
}
declare module "node:console" {
  function log(...args: any[]): any;
  function info(...args: any[]): any;
  function debug(...args: any[]): any;
  function warn(...args: any[]): any;
  function error(...args: any[]): any;
  function dir(...args: any[]): any;
  function time(...args: any[]): any;
  function timeEnd(...args: any[]): any;
  function timeLog(...args: any[]): any;
  function trace(...args: any[]): any;
  function assert(...args: any[]): any;
  function clear(...args: any[]): any;
  function count(...args: any[]): any;
  function countReset(...args: any[]): any;
  function group(...args: any[]): any;
  function groupEnd(...args: any[]): any;
  function table(...args: any[]): any;
  function dirxml(...args: any[]): any;
  function groupCollapsed(...args: any[]): any;
  function Console(...args: any[]): any;
  function profile(...args: any[]): any;
  function profileEnd(...args: any[]): any;
  function timeStamp(...args: any[]): any;
  function context(...args: any[]): any;
  function createTask(...args: any[]): any;
}
declare module "node:constants" {
  const RTLD_LAZY: number;
  const RTLD_NOW: number;
  const RTLD_GLOBAL: number;
  const RTLD_LOCAL: number;
  const RTLD_DEEPBIND: number;
  const E2BIG: number;
  const EACCES: number;
  const EADDRINUSE: number;
  const EADDRNOTAVAIL: number;
  const EAFNOSUPPORT: number;
  const EAGAIN: number;
  const EALREADY: number;
  const EBADF: number;
  const EBADMSG: number;
  const EBUSY: number;
  const ECANCELED: number;
  const ECHILD: number;
  const ECONNABORTED: number;
  const ECONNREFUSED: number;
  const ECONNRESET: number;
  const EDEADLK: number;
  const EDESTADDRREQ: number;
  const EDOM: number;
  const EDQUOT: number;
  const EEXIST: number;
  const EFAULT: number;
  const EFBIG: number;
  const EHOSTUNREACH: number;
  const EIDRM: number;
  const EILSEQ: number;
  const EINPROGRESS: number;
  const EINTR: number;
  const EINVAL: number;
  const EIO: number;
  const EISCONN: number;
  const EISDIR: number;
  const ELOOP: number;
  const EMFILE: number;
  const EMLINK: number;
  const EMSGSIZE: number;
  const EMULTIHOP: number;
  const ENAMETOOLONG: number;
  const ENETDOWN: number;
  const ENETRESET: number;
  const ENETUNREACH: number;
  const ENFILE: number;
  const ENOBUFS: number;
  const ENODATA: number;
  const ENODEV: number;
  const ENOENT: number;
  const ENOEXEC: number;
  const ENOLCK: number;
  const ENOLINK: number;
  const ENOMEM: number;
  const ENOMSG: number;
  const ENOPROTOOPT: number;
  const ENOSPC: number;
  const ENOSR: number;
  const ENOSTR: number;
  const ENOSYS: number;
  const ENOTCONN: number;
  const ENOTDIR: number;
  const ENOTEMPTY: number;
  const ENOTSOCK: number;
  const ENOTSUP: number;
  const ENOTTY: number;
  const ENXIO: number;
  const EOPNOTSUPP: number;
  const EOVERFLOW: number;
  const EPERM: number;
  const EPIPE: number;
  const EPROTO: number;
  const EPROTONOSUPPORT: number;
  const EPROTOTYPE: number;
  const ERANGE: number;
  const EROFS: number;
  const ESPIPE: number;
  const ESRCH: number;
  const ESTALE: number;
  const ETIME: number;
  const ETIMEDOUT: number;
  const ETXTBSY: number;
  const EWOULDBLOCK: number;
  const EXDEV: number;
  const PRIORITY_LOW: number;
  const PRIORITY_BELOW_NORMAL: number;
  const PRIORITY_NORMAL: number;
  const PRIORITY_ABOVE_NORMAL: number;
  const PRIORITY_HIGH: number;
  const PRIORITY_HIGHEST: number;
  const SIGHUP: number;
  const SIGINT: number;
  const SIGQUIT: number;
  const SIGILL: number;
  const SIGTRAP: number;
  const SIGABRT: number;
  const SIGIOT: number;
  const SIGBUS: number;
  const SIGFPE: number;
  const SIGKILL: number;
  const SIGUSR1: number;
  const SIGSEGV: number;
  const SIGUSR2: number;
  const SIGPIPE: number;
  const SIGALRM: number;
  const SIGTERM: number;
  const SIGCHLD: number;
  const SIGSTKFLT: number;
  const SIGCONT: number;
  const SIGSTOP: number;
  const SIGTSTP: number;
  const SIGTTIN: number;
  const SIGTTOU: number;
  const SIGURG: number;
  const SIGXCPU: number;
  const SIGXFSZ: number;
  const SIGVTALRM: number;
  const SIGPROF: number;
  const SIGWINCH: number;
  const SIGIO: number;
  const SIGPOLL: number;
  const SIGPWR: number;
  const SIGSYS: number;
  const UV_FS_SYMLINK_DIR: number;
  const UV_FS_SYMLINK_JUNCTION: number;
  const O_RDONLY: number;
  const O_WRONLY: number;
  const O_RDWR: number;
  const UV_DIRENT_UNKNOWN: number;
  const UV_DIRENT_FILE: number;
  const UV_DIRENT_DIR: number;
  const UV_DIRENT_LINK: number;
  const UV_DIRENT_FIFO: number;
  const UV_DIRENT_SOCKET: number;
  const UV_DIRENT_CHAR: number;
  const UV_DIRENT_BLOCK: number;
  const S_IFMT: number;
  const S_IFREG: number;
  const S_IFDIR: number;
  const S_IFCHR: number;
  const S_IFBLK: number;
  const S_IFIFO: number;
  const S_IFLNK: number;
  const S_IFSOCK: number;
  const O_CREAT: number;
  const O_EXCL: number;
  const UV_FS_O_FILEMAP: number;
  const UV_FS_O_TEMPORARY: number;
  const UV_FS_O_SHORT_LIVED: number;
  const UV_FS_O_SEQUENTIAL: number;
  const UV_FS_O_RANDOM: number;
  const O_NOCTTY: number;
  const O_TRUNC: number;
  const O_APPEND: number;
  const O_DIRECTORY: number;
  const O_NOATIME: number;
  const O_NOFOLLOW: number;
  const O_SYNC: number;
  const O_DSYNC: number;
  const O_DIRECT: number;
  const O_NONBLOCK: number;
  const S_IRWXU: number;
  const S_IRUSR: number;
  const S_IWUSR: number;
  const S_IXUSR: number;
  const S_IRWXG: number;
  const S_IRGRP: number;
  const S_IWGRP: number;
  const S_IXGRP: number;
  const S_IRWXO: number;
  const S_IROTH: number;
  const S_IWOTH: number;
  const S_IXOTH: number;
  const F_OK: number;
  const R_OK: number;
  const W_OK: number;
  const X_OK: number;
  const UV_FS_COPYFILE_EXCL: number;
  const COPYFILE_EXCL: number;
  const UV_FS_COPYFILE_FICLONE: number;
  const COPYFILE_FICLONE: number;
  const UV_FS_COPYFILE_FICLONE_FORCE: number;
  const COPYFILE_FICLONE_FORCE: number;
  const OPENSSL_VERSION_NUMBER: number;
  const SSL_OP_ALL: number;
  const SSL_OP_ALLOW_NO_DHE_KEX: number;
  const SSL_OP_ALLOW_UNSAFE_LEGACY_RENEGOTIATION: number;
  const SSL_OP_CIPHER_SERVER_PREFERENCE: number;
  const SSL_OP_CISCO_ANYCONNECT: number;
  const SSL_OP_COOKIE_EXCHANGE: number;
  const SSL_OP_CRYPTOPRO_TLSEXT_BUG: number;
  const SSL_OP_DONT_INSERT_EMPTY_FRAGMENTS: number;
  const SSL_OP_LEGACY_SERVER_CONNECT: number;
  const SSL_OP_NO_COMPRESSION: number;
  const SSL_OP_NO_ENCRYPT_THEN_MAC: number;
  const SSL_OP_NO_QUERY_MTU: number;
  const SSL_OP_NO_RENEGOTIATION: number;
  const SSL_OP_NO_SESSION_RESUMPTION_ON_RENEGOTIATION: number;
  const SSL_OP_NO_SSLv2: number;
  const SSL_OP_NO_SSLv3: number;
  const SSL_OP_NO_TICKET: number;
  const SSL_OP_NO_TLSv1: number;
  const SSL_OP_NO_TLSv1_1: number;
  const SSL_OP_NO_TLSv1_2: number;
  const SSL_OP_NO_TLSv1_3: number;
  const SSL_OP_PRIORITIZE_CHACHA: number;
  const SSL_OP_TLS_ROLLBACK_BUG: number;
  const ENGINE_METHOD_RSA: number;
  const ENGINE_METHOD_DSA: number;
  const ENGINE_METHOD_DH: number;
  const ENGINE_METHOD_RAND: number;
  const ENGINE_METHOD_EC: number;
  const ENGINE_METHOD_CIPHERS: number;
  const ENGINE_METHOD_DIGESTS: number;
  const ENGINE_METHOD_PKEY_METHS: number;
  const ENGINE_METHOD_PKEY_ASN1_METHS: number;
  const ENGINE_METHOD_ALL: number;
  const ENGINE_METHOD_NONE: number;
  const DH_CHECK_P_NOT_SAFE_PRIME: number;
  const DH_CHECK_P_NOT_PRIME: number;
  const DH_UNABLE_TO_CHECK_GENERATOR: number;
  const DH_NOT_SUITABLE_GENERATOR: number;
  const RSA_PKCS1_PADDING: number;
  const RSA_SSLV23_PADDING: number;
  const RSA_NO_PADDING: number;
  const RSA_PKCS1_OAEP_PADDING: number;
  const RSA_X931_PADDING: number;
  const RSA_PKCS1_PSS_PADDING: number;
  const RSA_PSS_SALTLEN_DIGEST: number;
  const RSA_PSS_SALTLEN_MAX_SIGN: number;
  const RSA_PSS_SALTLEN_AUTO: number;
  const defaultCoreCipherList: string;
  const TLS1_VERSION: number;
  const TLS1_1_VERSION: number;
  const TLS1_2_VERSION: number;
  const TLS1_3_VERSION: number;
  const POINT_CONVERSION_COMPRESSED: number;
  const POINT_CONVERSION_UNCOMPRESSED: number;
  const POINT_CONVERSION_HYBRID: number;
  const defaultCipherList: string;
}
declare module "node:crypto" {
  function createMac(...args: any[]): any;
  function getMacs(...args: any[]): any;
  function parsePKCS12(...args: any[]): any;
}
declare module "node:diagnostics_channel" {
  function BoundedChannel(...args: any[]): any;
}
declare module "node:domain" {
  function createDomain(...args: any[]): any;
  const active: any;
}
declare module "node:ffi" {
  const types: any;
}
declare module "node:fs" {
  function mkstemp(...args: any[]): any;
  function mkstempSync(...args: any[]): any;
  function openAsBlobSync(...args: any[]): any;
  function FileReadStream(...args: any[]): any;
  function FileWriteStream(...args: any[]): any;
}
declare module "node:fs/promises" {
  function mkstemp(...args: any[]): any;
}
declare module "node:http" {
  function isValidHeaderName(...args: any[]): any;
  function isValidHeaderValue(...args: any[]): any;
  function websocketMask(...args: any[]): any;
  function websocketUnmask(...args: any[]): any;
}
declare module "node:inspector/promises" {
  function open(...args: any[]): any;
  function close(...args: any[]): any;
  function url(...args: any[]): any;
  function waitForDebugger(...args: any[]): any;
  const console: any;
  const Network: any;
  const NetworkResources: any;
  const DOMStorage: any;
}
declare module "node:module" {
  const globalPaths: any;
}
declare module "node:perf_hooks" {
  function createSlidingWindowHistogram(...args: any[]): any;
  function importHistogram(...args: any[]): any;
}
declare module "node:process" {
  const moduleLoadList: any;
  function binding(...args: any[]): any;
  const domain: any;
  function reallyExit(...args: any[]): any;
  function openStdin(...args: any[]): any;
  function initgroups(...args: any[]): any;
}
declare module "node:querystring" {
  function unescapeBuffer(...args: any[]): any;
}
declare module "node:repl" {
  function isValidSyntax(...args: any[]): any;
}
declare module "node:sqlite" {
  function Database(...args: any[]): any;
  function Statement(...args: any[]): any;
  function Session(...args: any[]): any;
}
declare module "node:stream" {
  function isDestroyed(...args: any[]): any;
  function isDisturbed(...args: any[]): any;
  function destroy(...args: any[]): any;
}
declare module "node:sys" {
  function debug(...args: any[]): any;
  function isPartialDeepStrictEqual(...args: any[]): any;
  function markPromiseAsHandled(...args: any[]): any;
  const types: any;
  function debounce(...args: any[]): any;
  function throttle(...args: any[]): any;
}
declare module "node:test" {
  function expectFailure(...args: any[]): any;
  function skip(...args: any[]): any;
  function todo(...args: any[]): any;
  function only(...args: any[]): any;
  function getTestContext(...args: any[]): any;
  function run(...args: any[]): any;
  function suite(...args: any[]): any;
  const mock: any;
  const snapshot: any;
  const assert: any;
}
declare module "node:tls" {
  function convertALPNProtocols(...args: any[]): any;
}
declare module "node:url" {
  function resolveObject(...args: any[]): any;
}
declare type NodeInspectColor =
  | "reset"
  | "bold"
  | "dim"
  | "italic"
  | "underline"
  | "blink"
  | "inverse"
  | "hidden"
  | "strikethrough"
  | "doubleunderline"
  | "framed"
  | "overlined"
  | "black"
  | "red"
  | "green"
  | "yellow"
  | "blue"
  | "magenta"
  | "cyan"
  | "white"
  | "gray"
  | "grey"
  | "blackBright"
  | "redBright"
  | "greenBright"
  | "yellowBright"
  | "blueBright"
  | "magentaBright"
  | "cyanBright"
  | "whiteBright"
  | "bgBlack"
  | "bgRed"
  | "bgGreen"
  | "bgYellow"
  | "bgBlue"
  | "bgMagenta"
  | "bgCyan"
  | "bgWhite"
  | "bgGray"
  | "bgGrey"
  | "bgBlackBright"
  | "bgRedBright"
  | "bgGreenBright"
  | "bgYellowBright"
  | "bgBlueBright"
  | "bgMagentaBright"
  | "bgCyanBright"
  | "bgWhiteBright";

declare module "node:util" {
  function promisify<TResult>(fn: (callback: (err: Error | null, result: TResult) => void) => unknown): () => Promise<TResult>;
  function promisify(fn: (callback: (err: Error | null) => void) => unknown): () => Promise<void>;
  function promisify<T1, TResult>(fn: (arg1: T1, callback: (err: Error | null, result: TResult) => void) => unknown): (arg1: T1) => Promise<TResult>;
  function promisify<T1>(fn: (arg1: T1, callback: (err: Error | null) => void) => unknown): (arg1: T1) => Promise<void>;
  function promisify<T1, T2, TResult>(fn: (arg1: T1, arg2: T2, callback: (err: Error | null, result: TResult) => void) => unknown): (arg1: T1, arg2: T2) => Promise<TResult>;
  function promisify<T1, T2>(fn: (arg1: T1, arg2: T2, callback: (err: Error | null) => void) => unknown): (arg1: T1, arg2: T2) => Promise<void>;
  function promisify<T1, T2, T3, TResult>(fn: (arg1: T1, arg2: T2, arg3: T3, callback: (err: Error | null, result: TResult) => void) => unknown): (arg1: T1, arg2: T2, arg3: T3) => Promise<TResult>;
  function promisify<T1, T2, T3>(fn: (arg1: T1, arg2: T2, arg3: T3, callback: (err: Error | null) => void) => unknown): (arg1: T1, arg2: T2, arg3: T3) => Promise<void>;
  function promisify<T1, T2, T3, T4, TResult>(fn: (arg1: T1, arg2: T2, arg3: T3, arg4: T4, callback: (err: Error | null, result: TResult) => void) => unknown): (arg1: T1, arg2: T2, arg3: T3, arg4: T4) => Promise<TResult>;
  function promisify(fn: (...args: any[]) => unknown): (...args: any[]) => Promise<any>;
  function styleText(format: NodeInspectColor | NodeInspectColor[], text: string, options?: { validateStream?: boolean; stream?: unknown }): string;
  function debug(...args: any[]): any;
  function isPartialDeepStrictEqual(...args: any[]): any;
  function markPromiseAsHandled(...args: any[]): any;
  function debounce(...args: any[]): any;
  function throttle(...args: any[]): any;
}

declare module "node:fs/promises" {
  function glob(pattern: string | string[], options: { withFileTypes: true; cwd?: string; exclude?: string[] | ((entry: unknown) => boolean) }): AsyncIterableIterator<Dirent>;
  function glob(pattern: string | string[], options?: { cwd?: string; withFileTypes?: false; exclude?: string[] | ((entry: string) => boolean) }): AsyncIterableIterator<string>;
}

declare module "node:sqlite" {
  interface StatementSync {
    readonly sourceSQL: string;
    readonly expandedSQL: string;
    all(...anonymousParameters: any[]): Record<string, any>[];
    get(...anonymousParameters: any[]): Record<string, any> | undefined;
    run(...anonymousParameters: any[]): { changes: number | bigint; lastInsertRowid: number | bigint };
    iterate(...anonymousParameters: any[]): IterableIterator<Record<string, any>>;
    columns(): { column: string | null; database: string | null; name: string; table: string | null; type: string | null }[];
    setAllowBareNamedParameters(enabled: boolean): void;
    setAllowUnknownNamedParameters(enabled: boolean): void;
    setReadBigInts(enabled: boolean): void;
    setReturnArrays(enabled: boolean): void;
  }
  interface Session {
    changeset(): Uint8Array;
    patchset(): Uint8Array;
    close(): void;
  }
  interface DatabaseSync {
    readonly isOpen: boolean;
    readonly isTransaction: boolean;
    close(): void;
    open(): void;
    exec(source: string): void;
    prepare(source: string): StatementSync;
    createSession(options?: { table?: string; db?: string }): Session;
    applyChangeset(changeset: Uint8Array, options?: { filter?: (tableName: string) => boolean; onConflict?: (conflictType: number) => number }): boolean;
    enableLoadExtension(allow: boolean): void;
    loadExtension(path: string): void;
    function(name: string, optionsOrFn: any, fn?: any): void;
    location(dbName?: string): string | null;
  }
  class DatabaseSync {
    constructor(path: string | URL | Buffer, options?: { open?: boolean; readOnly?: boolean; allowExtension?: boolean; enableForeignKeyConstraints?: boolean; enableDoubleQuotedStringLiterals?: boolean; timeout?: number });
  }
  function backup(sourceDb: DatabaseSync, path: string | URL | Buffer, options?: { source?: string; target?: string; rate?: number; progress?: (info: { totalPages: number; remainingPages: number }) => void }): Promise<number>;
  const constants: Record<string, number>;
}
declare module "node:v8" {
  function setHeapProfileNearHeapLimit(...args: any[]): any;
}
declare module "node:zlib" {
  function crc32c(...args: any[]): any;
  const codes: any;
}

declare module "node:crypto" {
  function prng(size: number, callback?: (err: Error | null, buf: Buffer) => void): Buffer;
  function rng(size: number, callback?: (err: Error | null, buf: Buffer) => void): Buffer;
}
declare module "node:events" {
  const kMaxEventTargetListeners: symbol;
  const kMaxEventTargetListenersWarned: symbol;
}
declare module "node:module" {
  const wrapper: [string, string];
}
declare module "node:repl" {
  const builtinModules: string[];
}
declare module "node:zlib" {
  const Z_NO_FLUSH: number;
  const Z_PARTIAL_FLUSH: number;
  const Z_SYNC_FLUSH: number;
  const Z_FULL_FLUSH: number;
  const Z_FINISH: number;
  const Z_BLOCK: number;
  const Z_OK: number;
  const Z_STREAM_END: number;
  const Z_NEED_DICT: number;
  const Z_ERRNO: number;
  const Z_STREAM_ERROR: number;
  const Z_DATA_ERROR: number;
  const Z_MEM_ERROR: number;
  const Z_BUF_ERROR: number;
  const Z_VERSION_ERROR: number;
  const Z_NO_COMPRESSION: number;
  const Z_BEST_SPEED: number;
  const Z_BEST_COMPRESSION: number;
  const Z_DEFAULT_COMPRESSION: number;
  const Z_FILTERED: number;
  const Z_HUFFMAN_ONLY: number;
  const Z_RLE: number;
  const Z_FIXED: number;
  const Z_DEFAULT_STRATEGY: number;
  const ZLIB_VERNUM: number;
  const DEFLATE: number;
  const INFLATE: number;
  const GZIP: number;
  const GUNZIP: number;
  const DEFLATERAW: number;
  const INFLATERAW: number;
  const UNZIP: number;
  const ZSTD_DECOMPRESS: number;
  const ZSTD_COMPRESS: number;
  const Z_MIN_WINDOWBITS: number;
  const Z_MAX_WINDOWBITS: number;
  const Z_DEFAULT_WINDOWBITS: number;
  const Z_MIN_CHUNK: number;
  const Z_MAX_CHUNK: number;
  const Z_DEFAULT_CHUNK: number;
  const Z_MIN_MEMLEVEL: number;
  const Z_MAX_MEMLEVEL: number;
  const Z_DEFAULT_MEMLEVEL: number;
  const Z_MIN_LEVEL: number;
  const Z_MAX_LEVEL: number;
  const Z_DEFAULT_LEVEL: number;
  const ZSTD_e_continue: number;
  const ZSTD_e_flush: number;
  const ZSTD_e_end: number;
  const ZSTD_fast: number;
  const ZSTD_dfast: number;
  const ZSTD_greedy: number;
  const ZSTD_lazy: number;
  const ZSTD_lazy2: number;
  const ZSTD_btlazy2: number;
  const ZSTD_btopt: number;
  const ZSTD_btultra: number;
  const ZSTD_btultra2: number;
  const ZSTD_c_compressionLevel: number;
  const ZSTD_c_windowLog: number;
  const ZSTD_c_hashLog: number;
  const ZSTD_c_chainLog: number;
  const ZSTD_c_searchLog: number;
  const ZSTD_c_minMatch: number;
  const ZSTD_c_targetLength: number;
  const ZSTD_c_strategy: number;
  const ZSTD_c_enableLongDistanceMatching: number;
  const ZSTD_c_ldmHashLog: number;
  const ZSTD_c_ldmMinMatch: number;
  const ZSTD_c_ldmBucketSizeLog: number;
  const ZSTD_c_ldmHashRateLog: number;
  const ZSTD_c_contentSizeFlag: number;
  const ZSTD_c_checksumFlag: number;
  const ZSTD_c_dictIDFlag: number;
  const ZSTD_c_nbWorkers: number;
  const ZSTD_c_jobSize: number;
  const ZSTD_c_overlapLog: number;
  const ZSTD_d_windowLogMax: number;
  const ZSTD_CLEVEL_DEFAULT: number;
  const ZSTD_error_no_error: number;
  const ZSTD_error_GENERIC: number;
  const ZSTD_error_prefix_unknown: number;
  const ZSTD_error_version_unsupported: number;
  const ZSTD_error_frameParameter_unsupported: number;
  const ZSTD_error_frameParameter_windowTooLarge: number;
  const ZSTD_error_corruption_detected: number;
  const ZSTD_error_checksum_wrong: number;
  const ZSTD_error_literals_headerWrong: number;
  const ZSTD_error_dictionary_corrupted: number;
  const ZSTD_error_dictionary_wrong: number;
  const ZSTD_error_dictionaryCreation_failed: number;
  const ZSTD_error_parameter_unsupported: number;
  const ZSTD_error_parameter_combination_unsupported: number;
  const ZSTD_error_parameter_outOfBound: number;
  const ZSTD_error_tableLog_tooLarge: number;
  const ZSTD_error_maxSymbolValue_tooLarge: number;
  const ZSTD_error_maxSymbolValue_tooSmall: number;
  const ZSTD_error_stabilityCondition_notRespected: number;
  const ZSTD_error_stage_wrong: number;
  const ZSTD_error_init_missing: number;
  const ZSTD_error_memory_allocation: number;
  const ZSTD_error_workSpace_tooSmall: number;
  const ZSTD_error_dstSize_tooSmall: number;
  const ZSTD_error_srcSize_wrong: number;
  const ZSTD_error_dstBuffer_null: number;
  const ZSTD_error_noForwardProgress_destFull: number;
  const ZSTD_error_noForwardProgress_inputEmpty: number;
}
