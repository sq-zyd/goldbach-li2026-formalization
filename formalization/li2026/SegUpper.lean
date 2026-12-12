/-
# `SegUpper`: B3 三段的 `LO` / `HI` 两条上界（`B3Segments.lo` / `.hi`）

本文件处理 `Reduction.B3Segments` 的四条字段：

* **`lo`（`main.tex:295` 的 (15) 左端第一段）**：`S(𝒜_p; 𝒫(N), N^{1/k}) ≤ 主项 + ε·N/(p log²N)`；
* **`hi`（同式第三段）**：`S(𝒜_{p₁p₂p₃}; 𝒫(N), p₃) ≤ 主项 + ε·N/(p₁p₂p₃ log²N)`；
* `mid`（第二段，**下界**方向）与 `numeric`（求和↔积分）：留作 `SegSide` 的字段。

`lo` 与 `hi` 是**同一条** Selberg 上界引理的两次实例化。仓库里那条引理已经存在：

    `MomentBound.lo_le_of_moment_sixteen`
      `(S_C (AD (aSet N) q) N ((z:ℕ):ℝ) : ℝ) ≤ segMain N q z + errTerm N ε q`

它的矩条件（`MomentBound`）已被 `MomentBound.momentBound_holds` **无条件**证掉
（`divisorMoment N z ≤ 16 z²`），所以本文件唯一要补的是**层数搬运**：
`S_C` 只通过 `⌈z⌉₊` 依赖 `z`（`SieveCop.siftedCop` 的 `Finset.range ⌈z⌉₊`），而
`B3Interface.zLoN N k` 的定义就是 `⌈(N:ℝ)^(1/k)⌉₊`，因此
`S_C (…; N^{1/k}) = S_C (…; ↑(zLoN N k))` 是同一个 `Finset`（`S_C_rpow_eq_zLoN`）。

## 为什么 `mid` 必须留成输入（不是没做完）

`S3winC = lo − mid + hi`（`S3ExpansionCop.S3winC_eq_expansion`）。`mid` 带负号，要上界
`S3winC` 就必须对 `mid` 给**下界**，而仓库里所有筛法（`SelbergLinear` → `SelbergLink` →
`SelbergLambda` → `MomentBound`，以及 `SelbergSharpLargeSieve`、`AnalyticLargeSieve`）都只是
**上界**。下界需要 Iwaniec 的 `Λ`-型权（或 Buchstab `ω` 权 + 二阶项）给出
`S ≥ (1−o(1))·主项`，常数为 `1`——这是研究级的新构件。

## 为什么误差包络必须是**旧尺度**（`ε·N/(p·d·log²N)`，`ErrSum.errOf`）

`SelbergLinear.selbergShape_of_remEnvelope` 的误差槽是 `z²(1+log z)⁴`
（常数级，不是 `N` 的量级）。若改用 `RemEnvelope` 的新尺度 `εN/(p·d·z²)`，则
`∑_d card(d)² · εN/(p d z²) = εN/(p z²)·M(z) ≳ εN(log z)⁴/(p z²)`，要它 `≤ z²(1+log z)⁴`
就得 `εN/p ≤ z⁴`；而窗口里 `N/p ≥ N^{1−25/128} = N^{0.805} ≫ N^{4/11.49} = N^{0.348}`，
**不成立**。所以新尺度只能用于 Buchstab/switching 那一步（见 `B3Final` 文件头），
Selberg 上界这一步必须用旧尺度。

## `hi` 为什么比 `lo` 多一个真障碍：`AD` 的层数坍缩

`lo` 的 `S_C` 参数是单层 `AD (aSet N) p`，与引理的参数同形，搬运层数就够。
`hi` 的参数是**三层** `AD (AD (AD (aSet N) p₁) p₂) p₃`，而引理的是**单层** `AD (aSet N) q`
（`q = p₁p₂p₃`）：两层过滤 `p ∣ a` 与 `q ∣ a` 只有 `p, q` 互素时才等价，因此需要
`AD_AD_eq_of_coprime`。互素性免费——窗口保证 `p₃ < p₂ < p₁`：

* `p₃ < p₂`：`RsetC` 的 `Ico ⌈N^{1/k}⌉₊ p₂` 直接给出；
* `p₂ < p₁`：`p₂ < ⌈N^{100/1149}⌉₊` 经 `Nat.lt_ceil`（`n < ⌈a⌉₊ ↔ ↑n < a`）得
  `(p₂:ℝ) < N^{100/1149}`，而 `PsetWinC` 要求 `N^{100/1149} ≤ (p₁:ℝ)`。

三个不等 + `Nat.coprime_primes` ⇒ 两两互素 ⇒ 两层 `AD` 坍缩。

无未证占位、无自设公理、无全局选项设置。
-/
import Conjectures.Goldbach.Li2026.MomentBound
import Conjectures.Goldbach.Li2026.Reduction

namespace Li2026

open Filter
open scoped BigOperators

/-! ## 论文层 `N^{1/k}` 的**不透明**包装（绕过 `whnf` 爆炸）

`Real.rpow` 在本 fork 里是 Cauchy 表示：一旦 `(N : ℝ) ^ (1 / k)` 作为**字面原子**在一条
声明的陈述里出现三次以上（`QsetC` 一、`RsetC` 一、`S_C` 一），elan 的 `whnf` 在默认
`200000` 心跳内就不收敛（实测：`maxHeartbeats 1000000` 仍然超时，见 `lab/b3-segments-triage.md`）。

解决办法：把 `N^{1/k}` 包进 `def`（`def` 是 semireducible，`whnf` **不**展开它），
再让 `QsetC`/`RsetC` 的层参数走这个包装。语义完全不变（`PowLevel N k` 就是 `N^{1/k}`，
`Qwin`/`Rwin` 就是原来的 `QsetC`/`RsetC` 调用），接回 `B3Segments` 的原始形状靠 `rfl`。 -/

/-- 论文层 `N^{1/k}`（不透明包装，见本节说明）。 -/
noncomputable def PowLevel (N : ℕ) (k : ℝ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / k)

/-- `QsetC` 的论文层实例（`N^{1/k} ≤ p₂ < N^{100/1149}`）。 -/
noncomputable def Qwin (N : ℕ) (k : ℝ) : Finset ℕ :=
  QsetC N (PowLevel N k) ((N : ℝ) ^ (100 / 1149 : ℝ))

/-- `RsetC` 的论文层实例（`N^{1/k} ≤ p₃ < p₂`）。 -/
noncomputable def Rwin (N : ℕ) (k : ℝ) (p2 : ℕ) : Finset ℕ :=
  RsetC N (PowLevel N k) p2

/-! ## 层数搬运：`S_C` 只依赖 `⌈z⌉₊` -/

/-- `S_C` 只通过 `⌈z⌉₊` 依赖实数层 `z`（`siftedCop` 里是 `Finset.range ⌈z⌉₊`）。 -/
theorem S_C_eq_ceil (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_C A N z = S_C A N ((⌈z⌉₊ : ℕ) : ℝ) := by
  unfold S_C siftedCop
  simp

/-- **论文层数与整数层数一致**：`S_C (…; N^{1/k}) = S_C (…; ↑(zLoN N k))`，
因为 `zLoN N k = ⌈N^{1/k}⌉₊`（`B3Interface.lean:34`）。 -/
theorem S_C_rpow_eq_zLoN (A : Finset ℕ) (N : ℕ) (k : ℝ) :
    S_C A N ((N : ℝ) ^ ((1 : ℝ) / k)) = S_C A N ((zLoN N k : ℕ) : ℝ) := by
  rw [S_C_eq_ceil]
  unfold zLoN
  rfl

/-! ## 前提：`B3Segments` 里除 `lo`/`hi` 的形状之外，`lo`/`hi` 各自需要的数值包络 -/

/-- `lo` / `hi` 两条上界所需要的**数值与余项包络**（每条对应
`MomentBound.lo_le_of_moment_sixteen` 的三个数值前提），外加 `mid`（下界）与
`numeric`（求和↔积分）两块尚未证的内容。

字段与 `B3Segments` 的对应：
`loCoef/loRem/loNum` ⇒ `.lo`（`lo_of_side`）；
`hiCoef/hiRem/hiNum` ⇒ `.hi`（`hi_of_side`）；
`mid` ⇒ `.mid`；`numeric` ⇒ `.numeric`（原样搬运）。
`SegSide ⇒ B3Segments` 由 `B3Segments_of_side` **真证**。 -/
structure SegSide (N : ℕ) (k ε : ℝ) (D : IwaniecSieveData) : Prop where
  /-- `lo` 的系数条件：`ε·N/(p log²N) ≤ 1`。 -/
  loCoef : ∀ p ∈ PsetWinC N,
    ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ 1
  /-- `lo` 的余项包络（`ErrSum.errOf`，旧尺度 `εN/(p d log²N)`）。 -/
  loRem : ∀ p ∈ PsetWinC N, ∀ d ∈ (primorialCopN N (zLoN N k)).divisors,
    |(linSieve N p (zLoN N k) (squarefree_primorialCopN N (zLoN N k))).rem d|
      ≤ errOf N p (zLoN N k) ε d
  /-- `lo` 的数值前提（`LinkPremises.lo_le_of_premises` 的 `hnumeric` 形状）。 -/
  loNum : ∀ p ∈ PsetWinC N,
    ((N : ℝ) / (p : ℝ) + 1) / sieveProd N (zLoN N k)
        + ((zLoN N k : ℕ) : ℝ) ^ 2 * (1 + Real.log ((zLoN N k : ℕ) : ℝ)) ^ 4
      ≤ segMain N p (zLoN N k) + errTerm N ε p
  /-- `hi` 的系数条件（三元组版本）。 -/
  hiCoef : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ Qwin N k,
      ∀ p3 ∈ Rwin N k p2,
        ε * (N : ℝ) / (((p1 * p2 * p3 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ 1
  /-- `hi` 的余项包络（每个三元组各自的筛级 `p₃`）。 -/
  hiRem : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ Qwin N k,
      ∀ p3 ∈ Rwin N k p2,
        ∀ d ∈ (primorialCopN N p3).divisors,
          |(linSieve N (p1 * p2 * p3) p3 (squarefree_primorialCopN N p3)).rem d|
            ≤ errOf N (p1 * p2 * p3) p3 ε d
  /-- `hi` 的数值前提。 -/
  hiNum : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ Qwin N k,
      ∀ p3 ∈ Rwin N k p2,
        ((N : ℝ) / ((p1 * p2 * p3 : ℕ) : ℝ) + 1) / sieveProd N p3
            + (p3 : ℝ) ^ 2 * (1 + Real.log (p3 : ℝ)) ^ 4
          ≤ segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3)
  /-- `MID` 段：主项是**下界**（需要下界筛，仓库里没有；见文件头）。 -/
  mid : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ Qwin N k,
      segMain N (p1 * p2) (zLoN N k)
        ≤ (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
  /-- 三段求和与 `S3bound` 的比较（求和↔积分）。 -/
  numeric : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
    ≤ S3bound N D

/-! ## `LO`：由 Selberg 上界 + 层数搬运 -/

/-- **`B3Segments.lo`**：`S(𝒜_p; 𝒫(N), N^{1/k}) ≤ segMain N p (zLoN N k) + ε·N/(p log²N)`。

证明：`S_C_rpow_eq_zLoN` 把论文层 `N^{1/k}` 换成 `↑(zLoN N k)`，再直接调用
`MomentBound.lo_le_of_moment_sixteen`（其矩条件已无条件证掉）。 -/
theorem lo_of_side {N : ℕ} {k ε : ℝ} {D : IwaniecSieveData} (h : SegSide N k ε D)
    (hz3 : 3 ≤ zLoN N k) (hN : 2 ≤ N) (hε : 0 ≤ ε) :
    ∀ p ∈ PsetWinC N,
      (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        ≤ segMain N p (zLoN N k) + errTerm N ε p := by
  intro p hp
  rw [S_C_rpow_eq_zLoN (AD (aSet N) p) N k]
  exact lo_le_of_moment_sixteen hz3 hN (Finset.mem_filter.mp hp).2.1.pos hε
    (h.loCoef p hp) (h.loRem p hp) (h.loNum p hp)

/-! ## `AD` 两层坍缩（`hi` 的关键桥）

`hi` 的 `S_C` 参数是三层 `AD (AD (AD (aSet N) p1) p2) p3`，而 Selberg 上界引理的参数是
**单层** `AD (aSet N) q`（`q = p1 * p2 * p3`）。两层过滤 `p ∣ a` 与 `q ∣ a` 只有在
`p, q` 互素时才等价——这正是 `AD_AD_eq_of_coprime`。三个窗口里的素数两两不同
（`p3 < p2 < p1`，见 `hi` 的证明），所以互素性免费。 -/

/-- 互素时两层 `AD` 坍缩成一层：`AD (AD A p) q = AD A (p * q)`。 -/
theorem AD_AD_eq_of_coprime {A : Finset ℕ} {p q : ℕ} (h : Nat.Coprime p q) :
    AD (AD A p) q = AD A (p * q) := by
  ext a
  rw [AD_mem, AD_mem, AD_mem]
  constructor
  · rintro ⟨⟨ha, hp⟩, hq⟩
    exact ⟨ha, h.mul_dvd_of_dvd_of_dvd hp hq⟩
  · rintro ⟨ha, hpq⟩
    exact ⟨⟨ha, (dvd_mul_right p q).trans hpq⟩, (dvd_mul_left q p).trans hpq⟩

/-! ## `HI`：同一个引理，筛级取 `p₃`（内联进 `B3Segments_of_side`，理由见下）

`hi` 的陈述把 `N^{1/k}` 以三重量化 + 三层 `AD` 的形状出现；**另立一条定理**重述它，
`whnf` 在默认心跳内不收敛（`PowLevel` 包装也没能救，实测 `maxHeartbeats 1000000` 仍超时）。
但 `Reduction.B3Segments.hi` 的字段类型**已经**被 elaborator 处理过一次，直接在该字段的
目标上 `intro` 就不再重述这个形状——因此 `hi` 的证明写在 `B3Segments_of_side` 的结构字面量里。 -/

/-! ## 组装 -/

/-- **`SegSide ⇒ B3Segments`**（这是真证明，不是换名）：`lo`/`hi` 由同一条 Selberg 上界
引理给出，`mid`/`numeric` 原样搬运。 -/
theorem B3Segments_of_side {N : ℕ} {k ε : ℝ} {D : IwaniecSieveData} (h : SegSide N k ε D)
    (hz3 : 3 ≤ zLoN N k) (hN : 2 ≤ N) (hε : 0 ≤ ε) : B3Segments N k ε D where
  lo := lo_of_side h hz3 hN hε
  mid := h.mid
  hi := by
    intro p1 hp1 p2 hp2 p3 hp3
    have hp1p : p1.Prime := (Finset.mem_filter.mp hp1).2.1
    have hp1lo : (N : ℝ) ^ (100 / 1149 : ℝ) ≤ (p1 : ℝ) := (Finset.mem_filter.mp hp1).2.2.2
    have hp2p : p2.Prime := (Finset.mem_filter.mp hp2).2.1
    have hp2lt : p2 < ⌈(N : ℝ) ^ (100 / 1149 : ℝ)⌉₊ :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).2
    have hp3p : p3.Prime := (Finset.mem_filter.mp hp3).2.1
    have hp3lt : p3 < p2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp3).1).2
    have hx : (p2 : ℝ) < (N : ℝ) ^ (100 / 1149 : ℝ) := Nat.lt_ceil.mp hp2lt
    have hp21 : p2 < p1 := by
      have h2 : (p2 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le hx hp1lo
      exact_mod_cast h2
    have hne12 : p1 ≠ p2 := by omega
    have hne13 : p1 ≠ p3 := by omega
    have hne23 : p2 ≠ p3 := by omega
    have hc12 : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1p hp2p).mpr hne12
    have hc13 : Nat.Coprime p1 p3 := (Nat.coprime_primes hp1p hp3p).mpr hne13
    have hc23 : Nat.Coprime p2 p3 := (Nat.coprime_primes hp2p hp3p).mpr hne23
    have hc123 : Nat.Coprime (p1 * p2) p3 := Nat.coprime_mul_iff_left.mpr ⟨hc13, hc23⟩
    have hz3' : 3 ≤ p3 := by
      have h2 := hp3p.two_le
      have hne : p3 ≠ 2 := (Finset.mem_filter.mp hp3).2.2.1
      omega
    have hq : 0 < p1 * p2 * p3 := by
      have h1 : 0 < p1 := hp1p.pos
      have h2 : 0 < p2 := hp2p.pos
      have h3 : 0 < p3 := hp3p.pos
      positivity
    rw [AD_AD_eq_of_coprime hc12, AD_AD_eq_of_coprime hc123]
    exact lo_le_of_moment_sixteen hz3' hN hq hε
      (h.hiCoef p1 hp1 p2 hp2 p3 hp3) (h.hiRem p1 hp1 p2 hp2 p3 hp3)
      (h.hiNum p1 hp1 p2 hp2 p3 hp3)
  numeric := h.numeric

/-- 滤子版本：`SegSide` 对充分大的 `N` 成立 ⇒ `B3Segments` 对充分大的 `N` 成立
（正是 `Reduction.AllPremises.B3_segments` 需要的形状）。 -/
theorem B3_segments_of_side {k ε : ℝ} {D : IwaniecSieveData}
    (hN : ∀ᶠ N : ℕ in atTop, 2 ≤ N) (hz3 : ∀ᶠ N : ℕ in atTop, 3 ≤ zLoN N k)
    (hε : 0 ≤ ε) (hside : ∀ᶠ N : ℕ in atTop, SegSide N k ε D) :
    ∀ᶠ N : ℕ in atTop, B3Segments N k ε D := by
  filter_upwards [hN, hz3, hside] with N hN' hz3' hs
  exact B3Segments_of_side hs hz3' hN' hε

end Li2026
