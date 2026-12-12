/-
# `Reduction`: 归约的最终形态

本文件把整条链**合成一条定理**：

    `frozen_of_all_premises`：论文 §4 的若干块估计 ⇒ 平台冻结命题本体
    `∀ ε > 0, ∀ᶠ N, Even N → (1233/625 − ε) · theta N ≤ W N`

链（每一段都已机检，本文件只做拼装，不重证）：

    Frozen （= 上面的本体，`frozen_body_iff_platform` 是 `Iff.rfl`）
      ↑ `honest_implies_frozen`         -- `D12Bridge.lean:141`（吃掉 `D₁,₂ ≤ W + 1` 的 `+1`）
    `paperThmHonest`                    -- `D12Bridge.lean:133`（论文 (1)/(3) 的诚实形式，关于 `D₁,₂`）
      ↑ `paperThmHonest_of_inputs`      -- `MainChain.lean:135`（`D12_ge_of_interface`，`main.tex:577-581`）
    `LiInputs`（16 字段）               -- `MainChain.lean:79`
      ↑ 本文件 `liInputs_of_all`        -- 其中 `S3_le` **不是**前提，由 `B3Final.b3_of_remEnvelope` 推出

## 前提总表（前提 → 论文出处 → 我们证到哪）

| # | 前提（`AllPremises` 字段） | 论文出处 | 我们证到哪 |
|---|---|---|---|
| 1 | `S1_lower` | `main.tex:385`（式 (13)） | 定义落 `S1of`（`Interface.lean:161`，筛集 `𝒫(N)`），Buchstab 精确展开 `S1ofC_eq_expansion` 已证；**估计本身未证** |
| 2 | `S2_lower` | `main.tex:389`（式 (14)） | 同上，`S2of`（`Interface.lean:165`）+ `S2ofC_eq_expansion`；**估计未证** |
| 3 | `B3_rem` | `main.tex:308`（`O(N/z)`） | `RemEnvelope` 已定义（`RemEnvelope.lean`），`B3Final.remEnvelope_gives_partial_main` 把它压到主项的百分之一（`1/100·(N/p)·log z`）；**包络本身未证** |
| 4 | `B3_segments` | `main.tex:295` + `:314` | 三段筛计数（switching + Buchstab 双筛）与求和↔积分（`S3Certificate.integral_le`）；**未证** |
| 5 | `B4_integral` | `main.tex:399-405`（式 (16)） | `s3main` 已定义（`S3BoundExpr.lean:104`）；**数值积分未证**（这是 `10.436523` 这个数字的唯一来源） |
| 6 | `rest`（`RestEstimates`，12 条） | `main.tex:485/488/492/498/502/509/512/531/546/550/559/566`（式 (19)–(34)） | 仓库**无定义**（论文展开式未编码），S₄…S₁₅ 以自由函数 `ℕ → ℝ` 给出 |
| 7 | `comb` | `main.tex:291-312`，在 `:575-576` 使用（引理 l31） | `Thresholds.l31_regrouping` 只证了系数分组（纯算术）；**把十四个筛和合成 `≤ 4D₁,₂` 未证** |

`S3_le`（式 (16) 的右端）**不在**上表：它由 #3 + #4 + #5 经
`B3Final.b3_of_remEnvelope`（→ `b3_of_perPrime` → `s3_le_constant`）推出，见 `S3_le_of_b3`。

## 口径

`theta N = C(N)·N/(log N)²`，其中 `C(N) = C₂·∏_{p|N,p>2}(p−1)/(p−2)`、`C₂ = ChenCore.twinConst`
（`Li2026PaperImpliesFrozen.lean:49`）。`S3bound` 用的 `CN N = C₂·chenC N` 与之一致
（`S3BoundExpr.lean`，2026-12-12 修正）；`b3_of_remEnvelope` 直接给出
`S3winC N ≤ 10.436523 · theta N`，与 `LiInputs.S3_le` 逐字相同。

无未证占位、无自设公理、无全局选项设置；只 import 两个既有文件。
-/
import Conjectures.Goldbach.Li2026.MainChain
import Conjectures.Goldbach.Li2026.B3Final

namespace Li2026

open Filter
open scoped BigOperators

/-! ## 前提 6：论文 (19)–(34) 的十二条估计（`S₄ … S₁₅`） -/

/-- 论文 §4 剩下的十二条估计，按上/下界分成三组（`main.tex` 行号见各字段）。

S₄ … S₁₅ 在仓库里**没有定义**（论文各自的 Buchstab/switching 展开未编码），所以这里
以自由函数 `ℕ → ℝ` 给出；一旦某个 `S_j` 被真正编码，把对应字段换成「定义 + 已证估计」即可。
与 `LiInputs` 一致，十二条估计都只对**偶** `N` 陈述（奇 `N` 的下界是假的），故每个字段带
`Even N →`。 -/
structure RestEstimates (S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ) : Prop where
  /-- (19) `S₄ ≤ 3.311305·…`，`main.tex:485`。 -/
  S4_le : ∀ᶠ N : ℕ in atTop, Even N → S4 N ≤ (3311305 / 1000000) * theta N
  /-- (20) `S₅ ≤ 0.272301·…`，`main.tex:488`。 -/
  S5_le : ∀ᶠ N : ℕ in atTop, Even N → S5 N ≤ (272301 / 1000000) * theta N
  /-- (22) `S₆ ≤ 5.259433·…`，`main.tex:498`。 -/
  S6_le : ∀ᶠ N : ℕ in atTop, Even N → S6 N ≤ (5259433 / 1000000) * theta N
  /-- (21) `S₇ ≤ 2.659313·…`，`main.tex:492`。 -/
  S7_le : ∀ᶠ N : ℕ in atTop, Even N → S7 N ≤ (2659313 / 1000000) * theta N
  /-- (23) `S₈ ≥ 2.421452·…`，`main.tex:505`。 -/
  S8_ge : ∀ᶠ N : ℕ in atTop, Even N → (2421452 / 1000000) * theta N ≤ S8 N
  /-- (24) `S₉ ≥ 1.382532·…`，`main.tex:509`。 -/
  S9_ge : ∀ᶠ N : ℕ in atTop, Even N → (1382532 / 1000000) * theta N ≤ S9 N
  /-- (25) `S₁₀ ≥ 0.960457·…`，`main.tex:512`。 -/
  S10_ge : ∀ᶠ N : ℕ in atTop, Even N → (960457 / 1000000) * theta N ≤ S10 N
  /-- (28) `S₁₁ ≤ 1.30656·…`，`main.tex:536`。落点：`Switching.lean` 的 `S11sumC`
  （切换恒等式 `S11sumC_eq_card_APrime` 已证），上界未证。 -/
  S11_le : ∀ᶠ N : ℕ in atTop, Even N → S11 N ≤ (4083 / 3125) * theta N
  /-- (30) `S₁₂ ≤ 3.912436·…`，`main.tex:548`。 -/
  S12_le : ∀ᶠ N : ℕ in atTop, Even N → S12 N ≤ (3912436 / 1000000) * theta N
  /-- (31) `S₁₃ ≤ 2.835087·…`，`main.tex:550`。 -/
  S13_le : ∀ᶠ N : ℕ in atTop, Even N → S13 N ≤ (2835087 / 1000000) * theta N
  /-- (33) `S₁₄ ≤ 0.193502·…`，`main.tex:563`。 -/
  S14_le : ∀ᶠ N : ℕ in atTop, Even N → S14 N ≤ (193502 / 1000000) * theta N
  /-- (34) `S₁₅ ≤ 0.183611·…`，`main.tex:570`。 -/
  S15_le : ∀ᶠ N : ℕ in atTop, Even N → S15 N ≤ (183611 / 1000000) * theta N

/-! ## 前提 4：B3 的三段筛计数（逐 `N` 的合取） -/

/-- B3 的中间三层（`main.tex:295` 的窗口 + `:314` 的 Buchstab/switching 三段），**逐 `N`**：

* `lo`/`mid`/`hi`：切比雪夫加权筛在 `LO`/`MID`/`HI` 三段的**上界 / 下界**
  （正是 `B3Interface.B3PerPrime` 的三个字段，误差已编进 `errTerm N ε p`）；
* `numeric`：把三段界求和后与 `S3bound` 比较（对应 `S3Certificate.integral_le` 的求和↔积分）。

这一段是本文件**唯一**没有机检的部分：需要 switching 切换 + Buchstab 恒等式的双筛计数。

机械层的规格记录（第 66–67 步）：`SegUpper.SegSide` 的 v1 版本（`loCoef`/`loNum` 一对
`δ ≤ 1` 与 `z²(1+log z)⁴ ≤ δ`）**已废弃——它不可满足**；v2 改为每条 `lo`/`hi` 各一条
`LinkPremises.SieveErrBound`（`1/S + 真实误差和 ≤ errTerm`）。见 `lab/b3-numeric-premises.md`
第 5、9 节：v2 在 `nu q = 1/q` 下仍被数值推翻（`N = 10^6` 时误差和 2175.7 vs 预算 6.0），
诊断是局部密度应为 `1/(q-1)`（`aSet N` 的元素是 `N - q`）。

**撤回声明（第 68 步）**：`lo`/`hi` 目前**没有**机械层支撑。`SegUpper` 依赖
`LinkPremises.SieveErrBound`，而它在 `aSet N` 的真实密度 `1/(q-1)` 下为假（误差侧
`sum |lambda^2| |rem| = Theta(#A)` 而预算 `errTerm = Theta(#A / log N)`）；并且更根本地，
`segMain = (N/p)/sieveProd` 比筛后真主项 `#A * prod(1 - 1/(q-1))` 大
`Theta(log N * (log z)^2)`（`#A <= N/p` 丢一个 `log N`，`1/normalizer <= 1/S = normalizer`
再放大 `e^(2 gamma) (log z)^2`），所以这个上界天然成立、没有信息量。
本文件与 `SegUpper.lean` 里的桥（`lo_of_side`、`B3Segments_of_side`、`b3_of_remEnvelope`）
仍然有价值：它们证明「若 `SieveErrBound` 成立则 `lo`/`hi` 成立」。详见
`lab/b3-numeric-premises.md` 第 9、10 节。 -/
structure B3Segments (N : ℕ) (k ε : ℝ) (D : IwaniecSieveData) : Prop where
  /-- `LO` 段：`S(𝒜_p; 𝒫(N), N^{1/k}) ≤ N/p·∏(1−1/q)^{-1} + ε·N/(p log²N)`。 -/
  lo : ∀ p ∈ PsetWinC N,
    (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
      ≤ segMain N p (zLoN N k) + errTerm N ε p
  /-- `MID` 段：主项是**下界**（符号为负，故需要 `≥`）。 -/
  mid : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      segMain N (p1 * p2) (zLoN N k)
        ≤ (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
  /-- `HI` 段：筛级取 `p₃` 本身。

注（口径依赖，`SegUpper` 第 65 步实测）：本字段的 `S_C` 参数是**三层** `AD`
（`AD (AD (AD (aSet 𝓐) p₁) p₂) p₃`），而主项 `segMain N (p₁p₂p₃) p₃` 隐含的是**单层**
`AD (aSet N) (p₁p₂p₃)`。两层过滤 `p ∣ a` 与 `p₁p₂p₃ ∣ a` 只在 `p₁, p₂, p₃` **两两互素**时才等价
（`SegUpper.AD_AD_eq_of_coprime`），本字段的成立**依赖**于窗口给出该互素性
（`p₃ < p₂ < p₁`，见 `SegUpper` 文件头）。若以后放宽 `PsetWinC` 的下界使 `p₂` 可以与 `p₁` 重合，
本字段会变成**假**命题——放宽窗口时必须同步改这里。 -/
  hi : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      ∀ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
        (S_C (AD (AD (AD (aSet N) p1) p2) p3) N ((p3 : ℕ) : ℝ) : ℝ)
          ≤ segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3)
  /-- 三段汇总：`loMain + errSumLo − midMain + (hiMain + errSumHi) ≤ S3bound`。 -/
  numeric : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
    ≤ S3bound N D

/-! ## `S₃` 不是前提：由 B3 推出 -/

/-- `0 < ⌈N^{1/k}⌉₊`（`N ≥ 1`、`k > 0`）。 -/
theorem zLoN_pos {N : ℕ} {k : ℝ} (hN : 1 ≤ N) (hk : 0 < k) : 0 < zLoN N k := by
  have hx : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / k) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have h1 : (1 : ℝ) ≤ ((zLoN N k : ℕ) : ℝ) := hx.trans (Nat.le_ceil _)
  have h2 : 1 ≤ zLoN N k := by exact_mod_cast h1
  omega

/-- **`S₃ ≤ 10.436523·theta`**（论文式 (16)，`main.tex:405`）由 B3 的三块给出：

* `hrem`：`RemEnvelope`（式 (15) 的 `O(N/z)`，`main.tex:308`）+ 数值门槛 `1600ε ≤ log z`；
* `hseg`：三段筛计数 + 求和↔积分；
* `hint`：二维/三维数值积分 `s3main ≤ 10.436523·e^{−γ}/2`（B4）。

`PsetWinC N` 为空时右边由 `theta ≥ 0` 直接给出（左端是空和 `0`）。 -/
theorem S3_le_of_b3 {N : ℕ} {k ε : ℝ} {D : IwaniecSieveData}
    (hN : 4 ≤ N) (hk : 11.49 ≤ k) (hε : 0 ≤ ε)
    (hscale : 1600 * ε ≤ Real.log ((zLoN N k : ℕ) : ℝ))
    (hrem : ∀ p ∈ PsetWinC N, RemEnvelope N p (zLoN N k) ε)
    (hseg : B3Segments N k ε D)
    (hint : s3main D ≤ (10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2) :
    S3winC N ≤ (10.436523 : ℝ) * theta N := by
  classical
  by_cases hne : (PsetWinC N).Nonempty
  · obtain ⟨p1, hmem⟩ := hne
    have hp1 : 0 < p1 := (Finset.mem_filter.mp hmem).2.1.pos
    exact b3_of_remEnvelope N p1 k ε (zLoN N k) D hN hp1 hk hε rfl
      (zLoN_pos (by omega) (by linarith)) hscale (hrem p1 hmem)
      hseg.lo hseg.mid hseg.hi hseg.numeric hint
  · have hempty : PsetWinC N = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : S3winC N = 0 := by
      unfold S3winC
      rw [hempty]
      simp
    rw [hzero]
    exact mul_nonneg (by norm_num) (theta_nonneg N)

/-! ## 全部前提（七条） -/

/-- **整条链剩下的全部输入：七条**（不再是 `LiInputs` 的十六个字段）。

形状是 `AllPremises k ε D S4 … S15`：`k`（Buchstab 截断参数 `11.49`）、`ε`（筛法误差系数）
与 `D`（Iwaniec 筛数据）是**参数**，`S1_lower`/`S2_lower`/`B3_rem`/`B3_segments`/
`B4_integral`/`rest`/`comb` 是七条前提。`S3_le` 不在其中：它由 `B3_rem + B3_segments +
B4_integral` 推出（`S3_le_of_b3`）。

与 `LiInputs` 一致，所有含 `N` 的前提都只对**偶** `N` 陈述（`Even N →`）：论文的计数是
Goldbach 型表示，奇 `N` 下界不成立。`B4_integral` 是纯数值不等式（不含 `N`），保持原样。 -/
structure AllPremises (k ε : ℝ) (D : IwaniecSieveData)
    (S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ) : Prop where
  /-- 前提 1：(13) `S₁ ≥ 12.902021·C(N)N/(log N)²`，`main.tex:385`。 -/
  S1_lower : ∀ᶠ N : ℕ in atTop, Even N → (12902021 / 1000000) * theta N ≤ S1of N
  /-- 前提 2：(14) `S₂ ≥ 6.533916·C(N)N/(log N)²`，`main.tex:389`。 -/
  S2_lower : ∀ᶠ N : ℕ in atTop, Even N → (6533916 / 1000000) * theta N ≤ S2of N
  /-- 前提 3：式 (15) 的余项 `O(N/z)`（`main.tex:308`）+ 数值门槛 `1600ε ≤ log z`。 -/
  B3_rem : ∀ᶠ N : ℕ in atTop, Even N →
    1600 * ε ≤ Real.log ((zLoN N k : ℕ) : ℝ)
      ∧ ∀ p ∈ PsetWinC N, RemEnvelope N p (zLoN N k) ε
  /-- 前提 4：三段筛计数 + 求和↔积分（`main.tex:295`、`:314`）。 -/
  B3_segments : ∀ᶠ N : ℕ in atTop, Even N → B3Segments N k ε D
  /-- 前提 5：(16) 的数值积分（B4），`main.tex:399-405`。 -/
  B4_integral : s3main D ≤ (10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2
  /-- 前提 6：(19)–(34) 的十二条估计，`main.tex:485-570`。 -/
  rest : RestEstimates S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15
  /-- 前提 7：引理 l31 的组合（`main.tex:291-312`，`:575-576` 使用）。 -/
  comb : ∀ᶠ N : ℕ in atTop, Even N →
    3 * S1of N + S2of N + S8 N + S9 N + S10 N
        - (2 * S3winC N + S4 N + S5 N + S6 N + S7 N + 2 * S11 N + S12 N + S13 N
            + S14 N + S15 N) ≤ 4 * (D12 N : ℝ)

/-- 七条前提 ⇒ `LiInputs`（十六字段）：唯一非平凡的是 `S3_le`，走 `S3_le_of_b3`。 -/
theorem liInputs_of_all {k ε : ℝ} {D : IwaniecSieveData}
    {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (hk : 11.49 ≤ k) (hε : 0 ≤ ε) (h : AllPremises k ε D S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) :
    LiInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 := by
  refine
    { S1_ge := h.S1_lower
      S2_ge := h.S2_lower
      S3_le := ?_
      S4_le := h.rest.S4_le
      S5_le := h.rest.S5_le
      S6_le := h.rest.S6_le
      S7_le := h.rest.S7_le
      S8_ge := h.rest.S8_ge
      S9_ge := h.rest.S9_ge
      S10_ge := h.rest.S10_ge
      S11_le := h.rest.S11_le
      S12_le := h.rest.S12_le
      S13_le := h.rest.S13_le
      S14_le := h.rest.S14_le
      S15_le := h.rest.S15_le
      comb := h.comb }
  filter_upwards [h.B3_rem, h.B3_segments, eventually_ge_atTop (4 : ℕ)]
    with N hrem hseg hN
  intro hEven
  exact S3_le_of_b3 hN hk hε (hrem hEven).1 (hrem hEven).2 (hseg hEven) h.B4_integral

/-- 七条前提 ⇒ `paperThmHonest`（论文 (1)/(3) 关于 `D₁,₂` 的诚实形式）。 -/
theorem paperThmHonest_of_all {k ε : ℝ} {D : IwaniecSieveData}
    {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (hk : 11.49 ≤ k) (hε : 0 ≤ ε) (h : AllPremises k ε D S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) :
    paperThmHonest :=
  paperThmHonest_of_inputs (liInputs_of_all hk hε h)

/-- **归约的最终形态**：论文的七块估计 ⇒ 平台冻结命题**本体**（不是 `Frozen` 这个名字）：

    `∀ ε > 0, ∀ᶠ N, Even N → (1233/625 − ε) · theta N ≤ W N`。

与 `Li2026.Frozen` 的定义逐字相同（`frozen_body_iff_platform` 是 `Iff.rfl`）；
`ε` 的损失由 `honest_implies_frozen` 用 `theta → +∞` 吸收，`D₁,₂` 与 `W` 差的那一个
元素（`p = N − 1`）也被同一个 `ε·theta N` 吃掉，**不需要额外假设**。 -/
theorem frozen_of_all_premises {k ε : ℝ} {D : IwaniecSieveData}
    {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (hk : 11.49 ≤ k) (hε : 0 ≤ ε) (h : AllPremises k ε D S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) :
    ∀ ε' : ℝ, 0 < ε' → ∀ᶠ N : ℕ in atTop, Even N →
      (1233 / 625 - ε') * theta N ≤ (W N : ℝ) :=
  frozen_of_inputs (liInputs_of_all hk hε h)

/-- 上面那条与 `Li2026.Frozen` 是**同一个命题**（定义相同，`Iff.rfl`）。 -/
theorem frozen_body_iff_platform :
    (∀ ε' : ℝ, 0 < ε' → ∀ᶠ N : ℕ in atTop, Even N →
        (1233 / 625 - ε') * theta N ≤ (W N : ℝ)) ↔ Frozen :=
  Iff.rfl

/-- 阈值形式（复用 `frozen_iff_threshold`）：`∀ ε > 0` 存在 `N₀`，之后恒成立。 -/
theorem frozen_threshold_of_all_premises {k ε : ℝ} {D : IwaniecSieveData}
    {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (hk : 11.49 ≤ k) (hε : 0 ≤ ε) (h : AllPremises k ε D S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) :
    ∀ ε' : ℝ, 0 < ε' → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (1233 / 625 - ε') * theta N ≤ (W N : ℝ) :=
  fun ε' hε' => frozen_iff_threshold.mp (frozen_of_inputs (liInputs_of_all hk hε h)) ε' hε'

end Li2026
