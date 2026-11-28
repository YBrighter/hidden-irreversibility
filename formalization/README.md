# Lean formalization supplements

Fixed source: [paper/main.md](../paper/main.md), original public commit `eb8cfe895a19ddb7b58b123e7747e0164a1f830b`.

| Project | Verified scope in original author run | Entry |
|---|---|---|
| LF03 | Theorem 5: positive discrete-time parity dilation and converse, plus emission rank and exact-equilibrium resource consequences of Theorem 2. | [parity-dilation/README.md](parity-dilation/README.md) |

Each proof project uses Lean 4.19.0 and the same pinned Mathlib commit. The projects retain their original mathematical representations; they are independently checked, not a single unified Lean theorem. The supplied compiler reports refer to the original author runs. Follow each project’s README for a standalone rebuild.

This supplement is scoped to its explicit declarations. The original research paper, exact objects, review scope, and catalog are unchanged; the formalization files have their own [manifest](manifest.json).

## 中文说明

- **[LF03](parity-dilation/README.md)**：定理5 正概率离散时间奇偶平衡实现与逆向；发射秩保持及定理2的精确平衡资源推论。

公开版保留证明源码原字节、固定依赖、命题映射与原运行证据。各工程分别形式化，不将其称为整个论文的机器证明。许可及署名沿用[仓库许可](../LICENSE.md)。
