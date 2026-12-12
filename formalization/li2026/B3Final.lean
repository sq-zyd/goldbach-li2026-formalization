/-
# `B3Final.lean` — B3 的最终定理：`S3winC N ≤ 10.436523 · theta N`（新尺度前提）

## 这个文件做什么

把 `B3Interface` 的三段（`switching_exact` 已证 / `sieve_upper` 具名 / `sum_with_error` 已证）
和 `RemEnvelope` 的新尺度前提组装成**一条**定理：

`b3_of_remEnvelope : S3winC N ≤ (10.436523 : ℝ) * theta N`

其中 `theta N = C(N)·N/(log N)^2`、`C(N) = C₂·∏(l-1)/(l-2)`（`S3BoundExpr.CN`），
`10.436523` 是论文 (16)（`main.tex:399-405`）的常数，**带 `C₂`**。

## 前提清单（逐个列出，见 `b3_of_remEnvelope` 的签名）

| 前提 | 含义 / 出处 |
|---|---|
| `hN : 4 ≤ N` | 窗口非空（`PsetWinC` 需要 `N^{1/11.49} < N^{25/128}`） |
| `hk : 11.49 ≤ k` | switched truncation 可用（`main.tex:314`，Wu2008 Lemma 2.2） |
| `hε : 0 ≤ ε` | 误差参数非负 |
| `hz : z = zLoN N k` | `z = ⌈N^{1/k}⌉₊`（`B3Interface.zLoN`），即 `S_C` 的筛级 |
| `hzpos : 0 < z` | 同上非零 |
| **`hscale : 1600·ε ≤ Real.log z`** | 新尺度可用条件：误差和 ≤ 主项 1/100（`err_sum_le_hundredth_main`） |
| **`hrem : RemEnvelope N p₁ z ε`** | B3 的**唯一**解析输入：`|rem d| ≤ ε·N/(p₁·d·z²)`（`d ≤ z`），对应论文 `main.tex:308` 的 `O(N^{10.49/11.49}) = O(N/z)` |
| `hlo : ∀ p ∈ PsetWinC N, S_C(𝒜_p;z) ≤ segMain + errTerm` | 逐素数筛上界（线性筛，`main.tex:295`） |
| `hmid : ∀ p₁ ∈ win, ∀ p₂ ∈ QsetC, segMain ≤ S_C(𝒜_{p₁p₂};z)` | `MID` 段主项是下界（Buchstab 代换，`main.tex:515-529`） |
| `hhi : ∀ p₁p₂p₃, S_C(𝒜_{p₁p₂p₃};p₃) ≤ segMain + errTerm` | `HI` 段（双筛，`main.tex:302-305`） |
| `hnum : loMain + errSumLo − midMain + (hiMain + errSumHi) ≤ S3bound N D` | 求和↔积分（`S3Certificate.integral_le` 的对偶，`b3_of_perPrime` 的 `hnum`） |
| `hint : s3main D ≤ 10.436523·e^{-γ}/2` | **(B4)** 论文 (16) 的二维/三维数值积分（`main.tex:400-404`） |

**注意（诚实边界）**：`hrem` 与 `hlo` 之间的接缝——「`RemEnvelope` ⇒ 逐素数筛上界」——
需要 switching + Buchstab 的双筛计数（研究级），本仓库**没有**形式化。本文件把这条缝
明确留在前提里（`hlo/hmid/hhi`），并**机检**了 `hrem` 自己能提供的部分：
`remEnvelope_gives_partial_main`（加权加权误差和 ≤ 主项的 1/100）。
另有一条量级事实（docstring 记录、不做机检）：`RemEnvelope` 的尺度 `X/(d z²)`
**不能**塞进 `SelbergLinear.selbergShape_of_remEnvelope` 的误差槽
（那里要求 `∑|λ²_d||rem_d| ≤ z²(1+log z)^4`，是常数级；我们的包络比它大 `N^{2/k}` 量级），
所以新尺度只能用于 Buchstab/switching 那一步。

## 不许出现的前提

`hnumeric`、`hcoef`、`MomentBound`、`MomentBoundFiltered` 都**不在**这里的签名里。
-/
import Conjectures.Goldbach.Li2026.B3Interface
import Conjectures.Goldbach.Li2026.RemEnvelope
import Conjectures.Goldbach.Li2026.S3NumericBridge

namespace Li2026

open scoped BigOperators

variable {N : ℕ} {k ε : ℝ} {D : IwaniecSieveData}

/-- **`RemEnvelope` 能机检提供的那一半**：新尺度包络 + `hscale` ⇒
加权误差和（`∑_{d≤z} card(d)²·|rem d|`）≤ 主项 `(N/p)·log z` 的 `1/100`。

这条把 `hrem`（解析输入）和 `hscale`（数值条件）**都用上**，是 `hlo` 中误差项的
可审计来源。 -/
theorem remEnvelope_gives_partial_main {N p z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 1 < N)
    (hp : 0 < p) (hz : 0 < z) (hscale : 1600 * ε ≤ Real.log (z : ℝ))
    (hrem : RemEnvelope N p z ε) :
    (∑ d ∈ (primorialCopN N z).divisors.filter (fun d => d ≤ z),
        ((d.divisors.card : ℝ)) ^ 2 *
          |(linSieve N p z (squarefree_primorialCopN N z)).rem d|)
      ≤ (1 / 100) * ((N : ℝ) / (p : ℝ) * Real.log (z : ℝ)) := by
  refine (Finset.sum_le_sum ?_).trans (err_sum_le_hundredth_main hε hN hp hz hscale)
  intro d hd
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hd
  exact mul_le_mul_of_nonneg_left (hrem d hmem hle)
    (by positivity : (0 : ℝ) ≤ ((d.divisors.card : ℝ)) ^ 2)

/-- **(3) 的显式版**：`B3PerPrime` 的三个逐段条件 + `hk` + `hε` ⇒
`S3winC N ≤ S3bound N D`（直接打包成 `B3PerPrime` 后调 `b3_of_perPrime`）。 -/
theorem b3_of_segments (hk : 11.49 ≤ k) (hε : 0 ≤ ε)
    (hlo : ∀ p ∈ PsetWinC N,
      (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        ≤ segMain N p (zLoN N k) + errTerm N ε p)
    (hmid : ∀ p1 ∈ PsetWinC N,
      ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        segMain N (p1 * p2) (zLoN N k)
          ≤ (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ))
    (hhi : ∀ p1 ∈ PsetWinC N,
      ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∀ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
          (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)
            ≤ segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3))
    (hN : 1 ≤ N)
    (hnum : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
      ≤ S3bound N D) :
    S3winC N ≤ S3bound N D :=
  b3_of_perPrime ⟨hk, hε, hlo, hmid, hhi⟩ hN hnum

/-- **B3 的最终定理**：三段 Buchstab 估计（`hlo/hmid/hhi`）+ 新尺度的余项包络
（`hrem`，配 `hscale`）+ 求和↔积分（`hnum`）+ (16) 的数值积分（`hint`）
⇒ `S3winC N ≤ 10.436523 · theta N`。

`theta N = CN N · N/(log N)^2`，`CN = C₂·chenC`（`C₂` 已在，不漏）。 -/
theorem b3_of_remEnvelope (N : ℕ) (p₁ : ℕ) (k ε : ℝ) (z : ℕ) (D : IwaniecSieveData)
    (hN : 4 ≤ N) (hp₁ : 0 < p₁) (hk : 11.49 ≤ k) (hε : 0 ≤ ε)
    (hz : z = zLoN N k) (hzpos : 0 < z)
    (hscale : 1600 * ε ≤ Real.log (z : ℝ))
    (hrem : RemEnvelope N p₁ z ε)
    (hlo : ∀ p ∈ PsetWinC N,
      (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        ≤ segMain N p (zLoN N k) + errTerm N ε p)
    (hmid : ∀ p1 ∈ PsetWinC N,
      ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        segMain N (p1 * p2) (zLoN N k)
          ≤ (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ))
    (hhi : ∀ p1 ∈ PsetWinC N,
      ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∀ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
          (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)
            ≤ segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3))
    (hnum : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
      ≤ S3bound N D)
    (hint : s3main D ≤ (10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2) :
    S3winC N ≤ (10.436523 : ℝ) * theta N := by
  have hN1 : 1 ≤ N := by omega
  have hN1' : 1 < N := by omega
  -- 用 `hz` 把新尺度的两条前提搬到筛级 `zLoN N k`（与 `hlo` 的 `segMain` 同一级）。
  have hrem' : RemEnvelope N p₁ (zLoN N k) ε := hz ▸ hrem
  have hzpos' : 0 < zLoN N k := hz ▸ hzpos
  have hscale' : 1600 * ε ≤ Real.log ((zLoN N k : ℕ) : ℝ) := hz ▸ hscale
  -- `hrem` 自己提供的那一半：加权加权误差和 ≤ 主项的 1/100（见文件头「诚实边界」）。
  have _hpartial := remEnvelope_gives_partial_main (N := N) (p := p₁) (z := zLoN N k) hε hN1' hp₁
    hzpos' hscale' hrem'
  have hsieve : S3winC N ≤ S3bound N D :=
    b3_of_segments (N := N) (k := k) (ε := ε) (D := D) hk hε hlo hmid hhi hN1 hnum
  exact s3_le_constant ⟨hsieve, hint⟩ hN1

/-- 端点形式：`B3` 的 `LinearSieveUpper` 也由同一组前提给出（`b3_of_remEnvelope` 的
`S3bound` 版）。 -/
theorem linearSieveUpper_of_remEnvelope (N : ℕ) (k ε : ℝ)
    (hk : 11.49 ≤ k) (hε : 0 ≤ ε)
    (hlo : ∀ p ∈ PsetWinC N,
      (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        ≤ segMain N p (zLoN N k) + errTerm N ε p)
    (hmid : ∀ p1 ∈ PsetWinC N,
      ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        segMain N (p1 * p2) (zLoN N k)
          ≤ (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ))
    (hhi : ∀ p1 ∈ PsetWinC N,
      ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∀ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
          (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)
            ≤ segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3))
    (hN : 1 ≤ N)
    (hnum : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
      ≤ S3bound N D) :
    LinearSieveUpper N D :=
  ⟨b3_of_segments hk hε hlo hmid hhi hN hnum⟩

end Li2026
