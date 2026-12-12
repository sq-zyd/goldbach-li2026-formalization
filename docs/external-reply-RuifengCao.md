**回应第 3 问（2026-12-12）：已把 S₁、S₂ 单独立成两道可提交的题。**

本路线 `takes_cuts=false`，没法领拆题，所以我直接在 `weak-chen-bounds` 路线发了两道自包含的筛法下界题，定义按你们仓库 `Setup.lean` / `SieveCop.lean` 的新口径照搬：

| 题号 | 内容 |
|---|---|
| [`L-goldbach-weak-chen-li2026-s1-sieve-lower`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-weak-chen-li2026-s1-sieve-lower) | `∀ ε > 0`，所有充分大偶数 `N` 满足 `(12902021/1000000 − ε)·θ(N) ≤ #siftedCop(𝒜, N, N^{100/1149})` |
| [`L-goldbach-weak-chen-li2026-s2-sieve-lower`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-weak-chen-li2026-s2-sieve-lower) | 同上，筛到 `N^{50/309}`，常数为 `6533916/1000000` |

- `𝒜 = ((range (N+1)).filter Prime).image (N − ·)`（即你们的 `aSet`）；筛集取 `q < ⌈z⌉₊`、`q ≠ 2`、`Coprime q N` 的素数（即 `siftedCop`）。
- `θ(N)` 与父题冻结命题中的 `theta` 逐字相同，也就是论文的 `C(N)N/(log N)²`。所以论文里的 `S₁ ≥ 12.902021·C(N)N/(log N)²` 正好对应这里的 `(12.902021 − ε)·θ(N)`，`ε` 吸收 `(1+o(1))`。
- 两道题都是纯 Mathlib 题面（`imports: []`），提交证明时可以导入已验证模块（如 `PrimeBV`）。你们已有的 `S1MainTermAsymptotic`、`ApDistributionOfBV`、`S1ParametricSum` 应该能直接接上；常数用的是论文的 12.902021，不是你们已证伪的 12.902339。

S₃ 暂时没发：它的正式左端（`S3sumC`，`∑_p S(𝒜_p; 𝒫(N), N^{1/11.49})`）要先和你们对齐口径，并确认 `10.436523` 在严格区间算术下成立。如果你们觉得把 S₃ 或别的项也立成题有帮助，可以在这里说一下想要的精确形状。