# Third-party notices

The original Lean proofs, models, replay tools and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). The upstream notices below apply to their respective materials. This independent project is unaffiliated with DeepSeek and NVIDIA.

## DeepEP V1

The specification, examples, source references and experiment-derived declarations refer to [DeepEP at revision `9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee`](https://github.com/deepseek-ai/DeepEP/tree/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee). The upstream implementation is distributed separately. We reproduce its [root license](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/LICENSE) here to preserve the notice for any applicable material.

```text
MIT License

Copyright (c) 2025 DeepSeek

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## NVIDIA components

The upstream [IBGDA device header](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/csrc/kernels/ibgda_device.cuh#L1-L7) identifies portions derived from NVIDIA NVSHMEM. See also the upstream [installation notes](https://github.com/deepseek-ai/DeepEP/blob/9af0e0d0e74f3577af1979c9b9e1ac2cad0104ee/third-party/README.md#L3-L7). The header, the NVSHMEM patch, CUDA toolkit, device binaries and full instruction listings are excluded. The proofs use names, offsets and selected observations to describe the modeled behavior. Replaying them requires no NVIDIA software or hardware.

## External replay tools

- [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0) provides Lean, leanchecker and the standard library. See the pinned [Lean license](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/LICENSE) and [additional notices](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/LICENSES).
- [Python 3](https://docs.python.org/3/license.html), its standard library and the system tools used in the [quickstart](README.md#quickstart) are supplied by the reader.

These external distributions retain their own licenses. This repository includes the replay scripts and expected file digests. It does not bundle a toolchain.
