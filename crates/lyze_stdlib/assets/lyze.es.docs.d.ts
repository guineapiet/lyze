/**
 * The **`Error`** object represents a runtime error and is thrown when an error occurs.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Error)
 */
declare var Error: ErrorConstructor;

/**
 * The **`RangeError`** object indicates an error when a value is not in the set or range of allowed values.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/RangeError)
 */
declare var RangeError: RangeErrorConstructor;

/**
 * The **`TypeError`** object represents an error when an operation could not be performed, typically when a value is not of the expected type.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/TypeError)
 */
declare var TypeError: TypeErrorConstructor;

/**
 * The **`ReferenceError`** object represents an error when a variable that doesn't exist (or hasn't yet been initialized) in the current scope is referenced.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/ReferenceError)
 */
declare var ReferenceError: ReferenceErrorConstructor;

/**
 * The **`SyntaxError`** object represents an error when trying to interpret syntactically invalid code.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/SyntaxError)
 */
declare var SyntaxError: SyntaxErrorConstructor;

/**
 * The **`URIError`** object represents an error when a global URI handling function was used in a wrong way.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/URIError)
 */
declare var URIError: URIErrorConstructor;

/**
 * The **`EvalError`** object indicates an error regarding the global `eval()` function.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/EvalError)
 */
declare var EvalError: EvalErrorConstructor;

/**
 * The **`AggregateError`** object represents an error when several errors need to be wrapped in a single error.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/AggregateError)
 */
declare var AggregateError: AggregateErrorConstructor;

/**
 * The **`Map`** object holds key-value pairs and remembers the original insertion order of the keys.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Map)
 */
declare var Map: MapConstructor;

/**
 * The **`Set`** object lets you store unique values of any type, whether primitive values or object references.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Set)
 */
declare var Set: SetConstructor;

/**
 * The **`WeakMap`** object is a collection of key/value pairs whose keys must be objects or non-registered symbols, with values of any arbitrary JavaScript type, and which does not create strong references to its keys.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/WeakMap)
 */
declare var WeakMap: WeakMapConstructor;

/**
 * The **`WeakSet`** object lets you store weakly held objects in a collection.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/WeakSet)
 */
declare var WeakSet: WeakSetConstructor;

/**
 * The **`Promise`** object represents the eventual completion (or failure) of an asynchronous operation and its resulting value.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Promise)
 */
declare var Promise: PromiseConstructor;

/**
 * The **`Proxy`** object enables you to create a proxy for another object, which can intercept and redefine fundamental operations for that object.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Proxy)
 */
declare var Proxy: ProxyConstructor;

/**
 * The **`Reflect`** namespace object contains static methods for invokable interceptable JavaScript operations.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Reflect)
 */
declare var Reflect: typeof Reflect;

/**
 * **`Symbol`** is a built-in object whose constructor returns a symbol primitive that is guaranteed to be unique.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Symbol)
 */
declare var Symbol: SymbolConstructor;

/**
 * **`BigInt`** values represent numeric values which are too large to be represented by the `number` primitive.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/BigInt)
 */
declare var BigInt: BigIntConstructor;

/**
 * The **`Math`** namespace object contains static properties and methods for mathematical constants and functions.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Math)
 */
declare var Math: Math;

/**
 * The **`JSON`** namespace object contains static methods for parsing values from and converting values to JavaScript Object Notation (JSON).
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/JSON)
 */
declare var JSON: JSON;

/**
 * JavaScript **`Date`** objects represent a single moment in time in a platform-independent format.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Date)
 */
declare var Date: DateConstructor;

/**
 * The **`RegExp`** object is used for matching text with a pattern.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/RegExp)
 */
declare var RegExp: RegExpConstructor;

/**
 * The **`Object`** type represents one of JavaScript's data types and is used to store various keyed collections and more complex entities.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Object)
 */
declare var Object: ObjectConstructor;

/**
 * The **`Array`** object enables storing a collection of multiple items under a single variable name, and has members for performing common array operations.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Array)
 */
declare var Array: ArrayConstructor;

/**
 * The **`String`** object is used to represent and manipulate a sequence of characters.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/String)
 */
declare var String: StringConstructor;

/**
 * The **`Number`** object encapsulates numerical values and allows you to work with them.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Number)
 */
declare var Number: NumberConstructor;

/**
 * The **`Boolean`** object wraps a boolean value and converts values to booleans.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Boolean)
 */
declare var Boolean: BooleanConstructor;

/**
 * The **`Function`** object provides methods for functions. In JavaScript, every function is actually a `Function` object.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Function)
 */
declare var Function: FunctionConstructor;

/**
 * The **`Intl`** namespace object contains the constructors for the ECMAScript Internationalization API.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Intl)
 */
declare var Intl: typeof Intl;

/**
 * The **`ArrayBuffer`** object is used to represent a generic raw binary data buffer.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/ArrayBuffer)
 */
declare var ArrayBuffer: ArrayBufferConstructor;

/**
 * The **`SharedArrayBuffer`** object is used to represent a generic raw binary data buffer, similar to `ArrayBuffer`, that can be used to create views on shared memory.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/SharedArrayBuffer)
 */
declare var SharedArrayBuffer: SharedArrayBufferConstructor;

/**
 * The **`DataView`** view provides a low-level interface for reading and writing multiple number types in a binary `ArrayBuffer`.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/DataView)
 */
declare var DataView: DataViewConstructor;

/**
 * The **`Int8Array`** typed array represents an array of two's-complement 8-bit signed integers.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Int8Array)
 */
declare var Int8Array: Int8ArrayConstructor;

/**
 * The **`Uint8Array`** typed array represents an array of 8-bit unsigned integers.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Uint8Array)
 */
declare var Uint8Array: Uint8ArrayConstructor;

/**
 * The **`Uint8ClampedArray`** typed array represents an array of 8-bit unsigned integers clamped to 0-255.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Uint8ClampedArray)
 */
declare var Uint8ClampedArray: Uint8ClampedArrayConstructor;

/**
 * The **`Int16Array`** typed array represents an array of two's-complement 16-bit signed integers.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Int16Array)
 */
declare var Int16Array: Int16ArrayConstructor;

/**
 * The **`Uint16Array`** typed array represents an array of 16-bit unsigned integers.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Uint16Array)
 */
declare var Uint16Array: Uint16ArrayConstructor;

/**
 * The **`Int32Array`** typed array represents an array of two's-complement 32-bit signed integers.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Int32Array)
 */
declare var Int32Array: Int32ArrayConstructor;

/**
 * The **`Uint32Array`** typed array represents an array of 32-bit unsigned integers.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Uint32Array)
 */
declare var Uint32Array: Uint32ArrayConstructor;

/**
 * The **`Float32Array`** typed array represents an array of 32-bit floating point numbers in the platform byte order.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Float32Array)
 */
declare var Float32Array: Float32ArrayConstructor;

/**
 * The **`Float64Array`** typed array represents an array of 64-bit floating point numbers in the platform byte order.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Float64Array)
 */
declare var Float64Array: Float64ArrayConstructor;

/**
 * The **`BigInt64Array`** typed array represents an array of 64-bit signed integers in the platform byte order.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/BigInt64Array)
 */
declare var BigInt64Array: BigInt64ArrayConstructor;

/**
 * The **`BigUint64Array`** typed array represents an array of 64-bit unsigned integers in the platform byte order.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/BigUint64Array)
 */
declare var BigUint64Array: BigUint64ArrayConstructor;

/**
 * A **`WeakRef`** object lets you hold a weak reference to another object, without preventing that object from getting garbage-collected.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/WeakRef)
 */
declare var WeakRef: WeakRefConstructor;

/**
 * A **`FinalizationRegistry`** object lets you request a callback when a value is garbage-collected.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/FinalizationRegistry)
 */
declare var FinalizationRegistry: FinalizationRegistryConstructor;

/**
 * The global **`NaN`** property is a value representing Not-A-Number.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/NaN)
 */
declare var NaN: number;

/**
 * The global **`Infinity`** property is a numeric value representing infinity.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Infinity)
 */
declare var Infinity: number;

/**
 * The global **`undefined`** property represents the primitive value `undefined`.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/undefined)
 */
declare var undefined: undefined;

/**
 * The global **`globalThis`** property contains the global `this` value, which is usually akin to the global object.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/globalThis)
 */
declare var globalThis: typeof globalThis;

/**
 * The **`parseInt()`** function parses a string argument and returns an integer of the specified radix.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/parseInt)
 */
declare function parseInt(string: string, radix?: number): number;

/**
 * The **`parseFloat()`** function parses an argument (converting it to a string first if needed) and returns a floating point number.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/parseFloat)
 */
declare function parseFloat(string: string): number;

/**
 * The **`isNaN()`** function determines whether a value is `NaN`, first converting the value to a number if necessary.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/isNaN)
 */
declare function isNaN(number: number): boolean;

/**
 * The **`isFinite()`** function determines whether the passed value is a finite number.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/isFinite)
 */
declare function isFinite(number: number): boolean;

/**
 * The **`encodeURI()`** function encodes a URI by replacing each instance of certain characters by one, two, three, or four escape sequences representing the UTF-8 encoding of the character.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/encodeURI)
 */
declare function encodeURI(uri: string): string;

/**
 * The **`decodeURI()`** function decodes a Uniform Resource Identifier (URI) previously created by `encodeURI()` or by a similar routine.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/decodeURI)
 */
declare function decodeURI(encodedURI: string): string;

/**
 * The **`encodeURIComponent()`** function encodes a URI component by replacing each instance of certain characters by one, two, three, or four escape sequences representing the UTF-8 encoding of the character.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/encodeURIComponent)
 */
declare function encodeURIComponent(uriComponent: string | number | boolean): string;

/**
 * The **`decodeURIComponent()`** function decodes a Uniform Resource Identifier (URI) component previously created by `encodeURIComponent()` or by a similar routine.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/decodeURIComponent)
 */
declare function decodeURIComponent(encodedURIComponent: string): string;

/**
 * The **`atob()`** function decodes a string of data which has been encoded using Base64 encoding.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/atob)
 */
declare function atob(data: string): string;

/**
 * The **`btoa()`** function creates a Base64-encoded ASCII string from a binary string (a string in which each character in the string is treated as a byte of binary data).
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/btoa)
 */
declare function btoa(data: string): string;

/**
 * The **`structuredClone()`** method creates a deep clone of a given value using the structured clone algorithm.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/structuredClone)
 */
declare function structuredClone<T>(value: T, options?: StructuredSerializeOptions): T;

/**
 * The **`console`** object provides access to the debugging console.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/console)
 */
declare var console: Console;

/**
 * The global **`fetch()`** method starts the process of fetching a resource from the network, returning a promise that is fulfilled once the response is available.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/fetch)
 */
declare function fetch(input: RequestInfo | URL, init?: RequestInit): Promise<Response>;

/**
 * The **`setTimeout()`** method sets a timer which executes a function or specified piece of code once the timer expires.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/setTimeout)
 */
declare function setTimeout(handler: TimerHandler, timeout?: number, ...arguments: any[]): number;

/**
 * The **`setInterval()`** method repeatedly calls a function or executes a piece of code, with a fixed time delay between each call.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/setInterval)
 */
declare function setInterval(handler: TimerHandler, timeout?: number, ...arguments: any[]): number;

/**
 * The **`clearTimeout()`** method cancels a timer previously established by calling `setTimeout()`.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/clearTimeout)
 */
declare function clearTimeout(id: number | undefined): void;

/**
 * The **`clearInterval()`** method cancels a timer previously established by calling `setInterval()`.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/clearInterval)
 */
declare function clearInterval(id: number | undefined): void;

/**
 * The **`queueMicrotask()`** method queues a microtask to be executed.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/Window/queueMicrotask)
 */
declare function queueMicrotask(callback: VoidFunction): void;

