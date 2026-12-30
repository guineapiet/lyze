/**
 * A typed array of 16-bit floating point values.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Float16Array)
 */
interface Float16Array {
    readonly BYTES_PER_ELEMENT: number;
    readonly buffer: ArrayBufferLike;
    readonly byteLength: number;
    readonly byteOffset: number;
    readonly length: number;
    [index: number]: number;
    at(index: number): number | undefined;
    copyWithin(target: number, start: number, end?: number): this;
    every(predicate: (value: number, index: number, array: Float16Array) => unknown, thisArg?: any): boolean;
    fill(value: number, start?: number, end?: number): this;
    filter(predicate: (value: number, index: number, array: Float16Array) => any, thisArg?: any): Float16Array;
    find(predicate: (value: number, index: number, array: Float16Array) => boolean, thisArg?: any): number | undefined;
    findIndex(predicate: (value: number, index: number, array: Float16Array) => boolean, thisArg?: any): number;
    forEach(callbackfn: (value: number, index: number, array: Float16Array) => void, thisArg?: any): void;
    includes(searchElement: number, fromIndex?: number): boolean;
    indexOf(searchElement: number, fromIndex?: number): number;
    join(separator?: string): string;
    lastIndexOf(searchElement: number, fromIndex?: number): number;
    map(callbackfn: (value: number, index: number, array: Float16Array) => number, thisArg?: any): Float16Array;
    reduce(callbackfn: (previousValue: number, currentValue: number, currentIndex: number, array: Float16Array) => number, initialValue?: number): number;
    reverse(): Float16Array;
    set(array: ArrayLike<number>, offset?: number): void;
    slice(start?: number, end?: number): Float16Array;
    some(predicate: (value: number, index: number, array: Float16Array) => unknown, thisArg?: any): boolean;
    sort(compareFn?: (a: number, b: number) => number): this;
    subarray(begin?: number, end?: number): Float16Array;
    toLocaleString(): string;
    toString(): string;
}

interface Float16ArrayConstructor {
    readonly prototype: Float16Array;
    readonly BYTES_PER_ELEMENT: number;
    new (length: number): Float16Array;
    new (array: ArrayLike<number> | ArrayBufferLike): Float16Array;
    new (buffer: ArrayBufferLike, byteOffset?: number, length?: number): Float16Array;
    of(...items: number[]): Float16Array;
    from(arrayLike: ArrayLike<number>, mapfn?: (v: number, k: number) => number, thisArg?: any): Float16Array;
}

declare var Float16Array: Float16ArrayConstructor;

/**
 * Schedules immediate execution of a callback after I/O events.
 */
declare function setImmediate(callback: (...args: any[]) => void, ...args: any[]): any;

/**
 * Cancels an immediate object created by `setImmediate()`.
 */
declare function clearImmediate(immediateId: any): void;

interface ObjectConstructor {
    create(o: object | null, properties?: PropertyDescriptorMap): any;
}

/**
 * WebGPU entry point exposed via `navigator.gpu`.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/GPU)
 */
interface GPU {
    readonly wgslLanguageFeatures: any;
    requestAdapter(options?: any): Promise<GPUAdapter | null>;
    getPreferredCanvasFormat(): string;
}

/**
 * Represents a WebGPU adapter.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/GPUAdapter)
 */
interface GPUAdapter {
    readonly features: any;
    readonly limits: any;
    requestDevice(descriptor?: any): Promise<GPUDevice>;
}

/**
 * Represents a logical WebGPU device.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/GPUDevice)
 */
interface GPUDevice extends EventTarget {
    readonly queue: GPUQueue;
    readonly features: any;
    readonly limits: any;
    readonly lost: Promise<any>;
    createBuffer(descriptor: any): GPUBuffer;
    createTexture(descriptor: any): GPUTexture;
    createSampler(descriptor?: any): GPUSampler;
    createBindGroup(descriptor: any): GPUBindGroup;
    createBindGroupLayout(descriptor: any): GPUBindGroupLayout;
    createPipelineLayout(descriptor: any): GPUPipelineLayout;
    createShaderModule(descriptor: any): GPUShaderModule;
    createRenderPipeline(descriptor: any): GPURenderPipeline;
    createRenderPipelineAsync(descriptor: any): Promise<GPURenderPipeline>;
    createComputePipeline(descriptor: any): GPUComputePipeline;
    createComputePipelineAsync(descriptor: any): Promise<GPUComputePipeline>;
    createCommandEncoder(descriptor?: any): GPUCommandEncoder;
    createQuerySet(descriptor: any): GPUQuerySet;
    createRenderBundleEncoder(descriptor: any): GPURenderBundleEncoder;
    destroy(): void;
}

interface GPUQuerySet {
    readonly type: string;
    readonly count: number;
    destroy(): void;
}

interface GPUBuffer {
    readonly size: number;
    readonly usage: number;
    mapAsync(mode: number, offset?: number, size?: number): Promise<void>;
    getMappedRange(offset?: number, size?: number): ArrayBuffer;
    unmap(): void;
    destroy(): void;
}

interface GPUTexture {
    readonly width: number;
    readonly height: number;
    readonly depthOrArrayLayers: number;
    readonly mipLevelCount: number;
    readonly sampleCount: number;
    readonly format: string;
    readonly textureBindingViewDimension?: string;
    createView(descriptor?: any): GPUTextureView;
    destroy(): void;
}

interface GPUTextureView {}
interface GPUSampler {}
interface GPUBindGroup {}
interface GPUBindGroupLayout {}
interface GPUPipelineLayout {}
interface GPURenderPipeline {
    getBindGroupLayout(index: number): GPUBindGroupLayout;
}
interface GPUComputePipeline {
    getBindGroupLayout(index: number): GPUBindGroupLayout;
}
interface GPUShaderModule {}

interface GPUCommandEncoder {
    beginRenderPass(descriptor: any): GPURenderPassEncoder;
    beginComputePass(descriptor?: any): GPUComputePassEncoder;
    copyBufferToBuffer(source: GPUBuffer, sourceOffset: number, destination: GPUBuffer, destinationOffset: number, size: number): void;
    copyBufferToTexture(source: any, destination: any, copySize: any): void;
    copyTextureToBuffer(source: any, destination: any, copySize: any): void;
    copyTextureToTexture(source: any, destination: any, copySize: any): void;
    finish(descriptor?: any): GPUCommandBuffer;
}

interface GPURenderPassEncoder {
    setPipeline(pipeline: GPURenderPipeline): void;
    setBindGroup(index: number, bindGroup: GPUBindGroup | null, dynamicOffsets?: number[]): void;
    setVertexBuffer(slot: number, buffer: GPUBuffer | null, offset?: number, size?: number): void;
    setIndexBuffer(buffer: GPUBuffer, indexFormat: string, offset?: number, size?: number): void;
    setViewport(x: number, y: number, width: number, height: number, minDepth: number, maxDepth: number): void;
    setScissorRect(x: number, y: number, width: number, height: number): void;
    draw(vertexCount: number, instanceCount?: number, firstVertex?: number, firstInstance?: number): void;
    drawIndexed(indexCount: number, instanceCount?: number, firstIndex?: number, baseVertex?: number, firstInstance?: number): void;
    executeBundles(bundles: any[]): void;
    end(): void;
}

interface GPUComputePassEncoder {
    setPipeline(pipeline: GPUComputePipeline): void;
    setBindGroup(index: number, bindGroup: GPUBindGroup | null, dynamicOffsets?: number[]): void;
    dispatchWorkgroups(workgroupCountX: number, workgroupCountY?: number, workgroupCountZ?: number): void;
    end(): void;
}

interface GPUCommandBuffer {}

interface GPURenderBundleEncoder {
    setPipeline(pipeline: GPURenderPipeline): void;
    setBindGroup(index: number, bindGroup: GPUBindGroup | null, dynamicOffsets?: number[]): void;
    setVertexBuffer(slot: number, buffer: GPUBuffer | null, offset?: number, size?: number): void;
    setIndexBuffer(buffer: GPUBuffer, indexFormat: string, offset?: number, size?: number): void;
    setStencilReference(reference: number): void;
    setBlendConstant(color: any): void;
    draw(vertexCount: number, instanceCount?: number, firstVertex?: number, firstInstance?: number): void;
    drawIndexed(indexCount: number, instanceCount?: number, firstIndex?: number, baseVertex?: number, firstInstance?: number): void;
    drawIndirect(indirectBuffer: GPUBuffer, indirectOffset: number): void;
    drawIndexedIndirect(indirectBuffer: GPUBuffer, indirectOffset: number): void;
    finish(descriptor?: any): any;
}

declare var GPURenderBundleEncoder: {
    prototype: GPURenderBundleEncoder;
};

interface GPUQueue {
    submit(commandBuffers: GPUCommandBuffer[]): void;
    writeBuffer(buffer: GPUBuffer, bufferOffset: number, data: ArrayBuffer | ArrayBufferView, dataOffset?: number, size?: number): void;
    writeTexture(destination: any, data: ArrayBuffer | ArrayBufferView, dataLayout: any, size: any): void;
    copyExternalImageToTexture(source: any, destination: any, copySize: any): void;
    onSubmittedWorkDone(): Promise<void>;
}

interface GPUCanvasContext {
    configure(configuration: any): void;
    unconfigure(): void;
    getCurrentTexture(): GPUTexture;
}

declare var GPUBufferUsage: {
    readonly MAP_READ: number;
    readonly MAP_WRITE: number;
    readonly COPY_SRC: number;
    readonly COPY_DST: number;
    readonly INDEX: number;
    readonly VERTEX: number;
    readonly UNIFORM: number;
    readonly STORAGE: number;
    readonly INDIRECT: number;
    readonly QUERY_RESOLVE: number;
};

declare var GPUTextureUsage: {
    readonly COPY_SRC: number;
    readonly COPY_DST: number;
    readonly TEXTURE_BINDING: number;
    readonly STORAGE_BINDING: number;
    readonly RENDER_ATTACHMENT: number;
    readonly TRANSIENT_ATTACHMENT: number;
};

declare var GPUShaderStage: {
    readonly VERTEX: number;
    readonly FRAGMENT: number;
    readonly COMPUTE: number;
};

declare var GPUMapMode: {
    readonly READ: number;
    readonly WRITE: number;
};

declare var GPUColorWrite: {
    readonly RED: number;
    readonly GREEN: number;
    readonly BLUE: number;
    readonly ALPHA: number;
    readonly ALL: number;
};

/**
 * WebXR Device API entry point exposed via `navigator.xr`.
 *
 * [MDN Reference](https://developer.mozilla.org/en-US/docs/Web/API/XRSystem)
 */
interface XRSystem extends EventTarget {
    isSessionSupported(mode: string): Promise<boolean>;
    requestSession(mode: string, options?: any): Promise<XRSession>;
    offerSession(mode: string, options?: any): Promise<XRSession>;
}

interface XRSession extends EventTarget {
    readonly inputSources: XRInputSource[];
    readonly renderState: any;
    readonly environmentBlendMode?: string;
    readonly enabledFeatures?: string[];
    readonly visibilityState?: string;
    end(): Promise<void>;
    requestAnimationFrame(callback: (time: number, frame: XRFrame) => void): number;
    cancelAnimationFrame(handle: number): void;
    requestReferenceSpace(type: string): Promise<XRReferenceSpace>;
    updateRenderState(state?: any): void;
}

interface XRFrame {
    readonly session: XRSession;
    getViewerPose(referenceSpace: XRReferenceSpace): XRViewerPose | null;
    getPose(space: any, baseSpace: any): any;
    getJointPose?(joint: any, baseSpace: any): any;
}

interface XRReferenceSpace extends EventTarget {}

interface XRWebGLLayer {
    readonly framebuffer: WebGLFramebuffer | null;
    readonly framebufferWidth: number;
    readonly framebufferHeight: number;
    readonly ignoreDepthValues?: boolean;
    fixedFoveation?: number;
    getViewport(view: XRView): XRViewport | undefined;
}

declare var XRWebGLLayer: {
    new (session: XRSession, context: any, layerInit?: any): XRWebGLLayer;
};

interface XRRigidTransform {
    readonly position: DOMPointReadOnly;
    readonly orientation: DOMPointReadOnly;
    readonly matrix: Float32Array;
    readonly inverse: XRRigidTransform;
}

declare var XRRigidTransform: {
    new (position?: any, orientation?: any): XRRigidTransform;
};

interface XRView {
    readonly eye: string;
    readonly projectionMatrix: Float32Array;
    readonly transform: XRRigidTransform;
}

interface XRViewport {
    readonly x: number;
    readonly y: number;
    readonly width: number;
    readonly height: number;
}

interface XRViewerPose {
    readonly transform: XRRigidTransform;
    readonly views: XRView[];
}

interface XRInputSource {
    readonly handedness: string;
    readonly targetRayMode: string;
    readonly targetRaySpace: any;
    readonly gripSpace?: any;
    readonly gamepad?: any;
    readonly hand?: any;
    readonly profiles: string[];
}

interface XRWebGLBinding {
    readonly nativeProjectionScaleFactor: number;
    readonly usesDepthValues: boolean;
    createProjectionLayer(init?: any): any;
    createQuadLayer(init?: any): any;
    createCubeLayer(init?: any): any;
    createCylinderLayer(init?: any): any;
    createEquirectLayer(init?: any): any;
    getSubImage(layer: any, frame: XRFrame, eye?: string): any;
    getViewSubImage(layer: any, view: XRView): any;
    getReflectionCubeMap(lightProbe: any): any;
    getDepthInformation(view: XRView): any;
    getCameraImage?(camera: any): WebGLTexture | null;
    foveateBoundTexture?(target: number, fixed_foveation: number): void;
}

declare var XRWebGLBinding: {
    new (session: XRSession, context: any): XRWebGLBinding;
};

interface XRMediaBinding {
    createQuadLayer(video: any, init?: any): any;
    createCylinderLayer(video: any, init?: any): any;
    createEquirectLayer(video: any, init?: any): any;
}

declare var XRMediaBinding: {
    new (session: XRSession): XRMediaBinding;
};

interface Performance {
    readonly memory?: any;
}

interface Navigator {
    readonly gpu?: GPU;
    readonly xr?: XRSystem;
}

interface WebGLContextAttributes {
    xrCompatible?: boolean;
}

interface WebGL2RenderingContext {
    makeXRCompatible(): Promise<void>;
    bindFramebuffer(target: number, framebuffer: WebGLFramebuffer | null): void;
    readonly RGB4: number;
}

interface WebAssemblyTag {}
interface WebAssemblyException {
    readonly stack?: string;
    is(exceptionTag: any): boolean;
    getArg(exceptionTag: any, index: number): any;
}

declare namespace WebAssembly {
    var Exception: {
        prototype: WebAssemblyException;
        new (tag: any, payload: any[], options?: any): WebAssemblyException;
    };
    var Tag: {
        prototype: WebAssemblyTag;
        new (type: any): WebAssemblyTag;
    };
    function instantiateStreaming(source: any, importObject?: any): Promise<any>;
    function compileStreaming(source: any): Promise<any>;
}

interface ErrorConstructor {
    captureStackTrace?(targetObject: object, constructorOpt?: Function): void;
}
