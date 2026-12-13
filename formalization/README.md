# formalization/ —— Lean 源码

三个目录，**只有第一个是主交付**。

```
formalization/
├── li2026/    ★ 79 个 .lean / 18,375 行 / 939,907 B —— 主交付，全 sorry-free
├── Li2026/      9 个 .lean（Interface / Assembly / Buchstab / External /
│                HhTable / Interval / Setup / SieveReal / Thresholds）
│                —— 2026-12-11 的早期快照，功能已被 li2026/ 完全覆盖，留作历史
└── chain/       顶层归约链快照（D12Bridge / PaperImpliesFrozen /
                 PaperImpliesWeakChen + README）—— 与 li2026/MainChain.lean
                 同一思路的早期版本
```

## 为什么保留两个重复的目录

`Li2026/` 是我们在弄清论文编码（`𝒫(N)` vs 全体奇素数的区别）之前写的骨架，
接口名后来改过两轮。删掉会丢掉"当时是怎么想的"这条线索，但**不要从这里 import**：
以 `formalization/li2026/` 为准，模块名 `Conjectures.Goldbach.Li2026.*`。

## 怎么编译

本仓库**不带** `.lake/` 构建产物和 Mathlib 依赖，也不建议在低内存机器上 `lake build`
（`import Mathlib` 一次约 2 GB 峰值）。单文件检查：

```bash
lake env lean -o .lake/build/lib/lean/Conjectures/Goldbach/Li2026/X.olean \
              -i .lake/build/lib/lean/Conjectures/Goldbach/Li2026/X.ilean \
              Conjectures/Goldbach/Li2026/X.lean
```

注意 `lake env lean X.lean` **不写 olean**，改动后若别的文件 import 它，会读到旧版本。

## 文件分组

见 [li2026/README.md](li2026/README.md)（按 7 类列出全部 79 个文件及行数）。
