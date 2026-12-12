import Conjectures.Goldbach.Li2026.SieveCop

/-!
# `S₁₁` 的 Chen switching（`main.tex:517-522`）：定义层与纯计数桥

论文 (17)（`main.tex:517`）：

`S₁₁ = Σ_{N^{1/2−3/11.49} ≤ p₁ < p₂ < (N/p₁)^{1/2}, (p₁p₂,N)=1} S(𝒜_{p₁p₂}; 𝒫(N p₁), p₂)
     = S(𝒜′; 𝒫(N), N^{1/2})`，

其中 `𝒜′ = {N − p₁p₂m : ...}`（`main.tex:521`）。

本文件做**左端**的忠实编码与纯计数桥：

* `P11 N`：下标窗口 `(p₁, p₂)`；
* `siftedSw A N p₁ z`：筛集 `𝒫(N p₁)`（与 `N·p₁` 互素的奇素数之积），`S_Sw` 是硬计数；
* `S11sumC N`：(17) 的左端；
* `APrime N`：(17) 右端的元素集（左端计数到的元素之集），`mem_APrime` 给出论文的
  「`a = p₁p₂m` + 因子条件」刻画；
* `S11sumC_eq_card_APrime`：`SwitchingUnique N → S11sumC N = (APrime N).card`。

## 口径（三条，必须记）

1. **筛集是 `𝒫(N p₁)`，不是 `𝒫(N)`**。`𝒜_{p₁p₂}` 的元素被 `p₁` 整除，而 `p₁ < p₂`；
   若用 `𝒫(N)`（与 `N` 互素的素数之积）在水平 `p₂` 处筛，`p₁` 会把每个元素都筛掉，
   计数恒为 `0`。这正是 (17) 左端写 `𝒫(N p₁)` 的原因，也是本层不能直接用 `S_C` 的原因。
2. **`m` 的因子条件用筛集形式**：
   `∀ q, q.Prime → q < p₂ → q ≠ 2 → (q,N)=1 → (q,p₁)=1 → ¬ q ∣ m`。
   论文（`main.tex:521`）的 prose 条件「`p′ | m ⇒ p′ > p₂` 或 `p′ = p₁`」与它的差别只有：
   我们的筛集 `𝒫` 本来就不含 `2` 和与 `N`（及 `p₁`）不互素的素数，所以那几类 `p′` 不出现。
3. **`SwitchingUnique`**：每个 `a` 至多对应一个窗口对 `(p₁,p₂)`。数学上应当成立
   （`p₁` 是 `a` 的最小素因子、`p₂` 是第二小的**相异**素因子，因为 `m` 的素因子都 `> p₂`
   或 `= p₁`），但本文件不证它——它作为**假设**出现在主定理里（`lab/blockers.md` M6）。

## (17) 右端第二等式的口径缺口（M6）

论文把右端写成 `S(𝒜′; 𝒫(N), N^{1/2})`。在本编码下这**不能照字面取**：`𝒜′` 的元素
`a = p₁p₂m` 被 `p₁` 整除，而 `p₁ < N^{1/2}` 且 `(p₁,N)=1`，所以 `𝒫(N)` 在水平 `N^{1/2}`
的筛集必定把每个元素都筛掉 ⇒ 字面右端恒为 `0`。因此本文件把 (17) 的**内容**表述为元素计数
`S11sumC N = (APrime N).card`（不带第二重筛），并把「右端到底筛谁（`m` 还是 `a`、
筛集是 `𝒫(N)` 还是 `𝒫(Np₁)`）」记成 M6 待拍板。
-/

namespace Li2026

open scoped BigOperators

/-- `1/2 - 3/11.49 = 183/766`（与 `Thresholds.l31_half_sub_three` 一致）。 -/
theorem switchingLowerExponent : (1 / 2 - 3 / 11.49 : ℝ) = 183 / 766 := by
  norm_num

/-- 窗口对 `(p₁,p₂)`：`N^{1/2−3/11.49} ≤ p₁ < p₂ < (N/p₁)^{1/2}`、`(p₁p₂,N)=1`（`main.tex:517`）。

上界 `p ≤ N` 由窗口条件本身蕴含（`p₁p₂² < N` ⇒ `p₁ < N`、`p₂ < N`），写进 `range (N+1)`
只是为了让 `Finset` 有界，不是额外的数学条件。 -/
noncomputable def P11 (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
    (fun pq : ℕ × ℕ =>
      pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ Nat.Coprime (pq.1 * pq.2) N ∧
        (N : ℝ) ^ ((183 : ℝ) / 766) ≤ (pq.1 : ℝ) ∧
        (pq.2 : ℝ) < Real.sqrt ((N : ℝ) / (pq.1 : ℝ)))

/-- 筛集 `𝒫(N p₁)` 的硬计数：`siftedSw A N p₁ z` 是 `A` 中不被 `z` 以下的
「与 `N·p₁` 互素的奇素数」整除的元素。 -/
noncomputable def siftedSw (A : Finset ℕ) (N p₁ : ℕ) (z : ℝ) : Finset ℕ :=
  A.filter (fun a : ℕ =>
    ∀ q ∈ ((Finset.range ⌈z⌉₊).filter
        (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N ∧ Nat.Coprime q p₁)), ¬ q ∣ a)

/-- `siftedSw` 的成员展开形式。 -/
theorem mem_siftedSw {A : Finset ℕ} {N p₁ : ℕ} {z : ℝ} {a : ℕ} :
    a ∈ siftedSw A N p₁ z ↔
      a ∈ A ∧ ∀ q ∈ ((Finset.range ⌈z⌉₊).filter
        (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N ∧ Nat.Coprime q p₁)), ¬ q ∣ a :=
  Finset.mem_filter

/-- `S(𝒜; 𝒫(N p₁), z)` 的硬计数版。 -/
noncomputable def S_Sw (A : Finset ℕ) (N p₁ : ℕ) (z : ℝ) : ℕ :=
  (siftedSw A N p₁ z).card

/-- (17) 的左端 `S₁₁`（`main.tex:517`）。 -/
noncomputable def S11sumC (N : ℕ) : ℕ :=
  ∑ pq ∈ P11 N, S_Sw (AD (AD (aSet N) pq.1) pq.2) N pq.1 (pq.2 : ℝ)

/-- 窗口集合 `P11 N` 的成员展开形式。 -/
theorem mem_P11 {N p₁ p₂ : ℕ} :
    (p₁, p₂) ∈ P11 N ↔
      (p₁ ≤ N ∧ p₂ ≤ N) ∧
        (p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ Nat.Coprime (p₁ * p₂) N ∧
          (N : ℝ) ^ ((183 : ℝ) / 766) ≤ (p₁ : ℝ) ∧
          (p₂ : ℝ) < Real.sqrt ((N : ℝ) / (p₁ : ℝ))) := by
  simp [P11, Finset.mem_filter, Finset.mem_product, Finset.mem_range]

/-- 从「被 `(p₁,p₂)` 计数」的元素里抽出 `m` 与因子条件。 -/
theorem exists_factorization_of_mem_siftedSw {N p₁ p₂ a : ℕ}
    (hpq : (p₁, p₂) ∈ P11 N)
    (ha : a ∈ siftedSw (AD (AD (aSet N) p₁) p₂) N p₁ (p₂ : ℝ)) :
    ∃ m : ℕ, a = p₁ * p₂ * m ∧
      ∀ q : ℕ, q.Prime → q < p₂ → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁ → ¬ q ∣ m := by
  obtain ⟨⟨_, _⟩, hpr1, hpr2, hlt, _, _, _⟩ := (mem_P11).mp hpq
  obtain ⟨hA, hsie⟩ := (mem_siftedSw).mp ha
  have hA2 : a ∈ AD (aSet N) p₁ := (AD_mem.mp hA).1
  have hdvd2 : p₂ ∣ a := (AD_mem.mp hA).2
  have hdvd1 : p₁ ∣ a := (AD_mem.mp hA2).2
  have hne : p₁ ≠ p₂ := by omega
  have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hpr1 hpr2).mpr hne
  obtain ⟨m, hm⟩ := hcop12.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
  refine ⟨m, hm, ?_⟩
  intro q hq hqlt hq2 hqN hq1 hqm
  apply hsie q ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.ceil_natCast]
    exact ⟨hqlt, hq, hq2, hqN, hq1⟩
  · rw [hm]
    exact dvd_mul_of_dvd_right hqm (p₁ * p₂)

/-- (17) 右端的元素集 `𝒜′`：左端计数到的那些 `a` 组成的集合。 -/
noncomputable def APrime (N : ℕ) : Finset ℕ :=
  ((P11 N).sigma (fun pq => siftedSw (AD (AD (aSet N) pq.1) pq.2) N pq.1 (pq.2 : ℝ))).image
    (fun x : Sigma fun _ : ℕ × ℕ => ℕ => x.2)

/-- (17) 右端的元素集，按论文（`main.tex:521`）的「`a = p₁p₂m` + 因子条件」刻画。 -/
theorem mem_APrime {N a : ℕ} :
    a ∈ APrime N ↔
      a ∈ aSet N ∧
        ∃ p₁ p₂ m : ℕ,
          p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ Nat.Coprime (p₁ * p₂) N ∧
            (N : ℝ) ^ ((183 : ℝ) / 766) ≤ (p₁ : ℝ) ∧
            (p₂ : ℝ) < Real.sqrt ((N : ℝ) / (p₁ : ℝ)) ∧
            p₁ ≤ N ∧ p₂ ≤ N ∧ a = p₁ * p₂ * m ∧
            ∀ q : ℕ, q.Prime → q < p₂ → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁ → ¬ q ∣ m := by
  constructor
  · intro ha
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
    rcases x with ⟨⟨p₁, p₂⟩, b⟩
    have hxmem : (p₁, p₂) ∈ P11 N := (Finset.mem_sigma.mp hx).1
    have hxsub : b ∈ siftedSw (AD (AD (aSet N) p₁) p₂) N p₁ (p₂ : ℝ) :=
      (Finset.mem_sigma.mp hx).2
    obtain ⟨⟨hle1, hle2⟩, hpr1, hpr2, hlt, hcop, hw1, hw2⟩ := (mem_P11).mp hxmem
    obtain ⟨hA, _⟩ := (mem_siftedSw).mp hxsub
    have hA2 : b ∈ AD (aSet N) p₁ := (AD_mem.mp hA).1
    have hbS : b ∈ aSet N := (AD_mem.mp hA2).1
    obtain ⟨m, hm, hmcond⟩ := exists_factorization_of_mem_siftedSw hxmem hxsub
    refine ⟨?_, p₁, p₂, m, hpr1, hpr2, hlt, hcop, hw1, hw2, hle1, hle2, ?_, ?_⟩
    · rw [← hxa]
      exact hbS
    · rw [← hxa]
      exact hm
    · intro q hq hqlt hq2 hqN hq1 hqm
      exact hmcond q hq hqlt hq2 hqN hq1 hqm
  · intro ⟨haS, p₁, p₂, m, hpr1, hpr2, hlt, hcop, hw1, hw2, hle1, hle2, ham, hmcond⟩
    refine Finset.mem_image.mpr ⟨⟨(p₁, p₂), a⟩, ?_, rfl⟩
    refine Finset.mem_sigma.mpr ⟨(mem_P11).mpr ⟨⟨hle1, hle2⟩, hpr1, hpr2, hlt, hcop, hw1, hw2⟩, ?_⟩
    have hdvd1 : p₁ ∣ a := by
      rw [ham]
      exact dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) m
    have hdvd2 : p₂ ∣ a := by
      rw [ham]
      exact dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) m
    refine (mem_siftedSw).mpr ⟨?_, ?_⟩
    · exact AD_mem.mpr ⟨AD_mem.mpr ⟨haS, hdvd1⟩, hdvd2⟩
    · intro q hqmem hqdiv
      obtain ⟨hqlt, hq, hq2, hqN, hq1⟩ := Finset.mem_filter.mp hqmem
      have hqlt' : q < p₂ := by simpa [Nat.ceil_natCast] using hqlt
      have hqne2 : q ≠ p₂ := by omega
      have hqcop2 : Nat.Coprime q p₂ := (Nat.coprime_primes hq hpr2).mpr hqne2
      have hqm : q ∣ m := by
        have h : q ∣ p₁ * (p₂ * m) := by
          have h' : q ∣ a := hqdiv
          rw [ham, mul_assoc] at h'
          exact h'
        have h2 : q ∣ p₂ * m := Nat.Coprime.dvd_of_dvd_mul_left hq1 h
        exact Nat.Coprime.dvd_of_dvd_mul_left hqcop2 h2
      exact hmcond q hq hqlt' hq2 hqN hq1 hqm

/-- 论文 (17) 右端 `S(𝒜′; 𝒫(N), N^{1/2})` 的字面编码（见文件头 M6 缺口说明）。 -/
noncomputable def S11rhsC (N : ℕ) : ℕ :=
  ((APrime N).filter (fun a : ℕ =>
    ∀ q ∈ ((Finset.range ⌈Real.sqrt (N : ℝ)⌉₊).filter
        (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N)), ¬ q ∣ a)).card

/-- **唯一性假设**（M6）：满足 `a = p₁p₂m` 与因子条件的窗口对 `(p₁,p₂)` 由 `a` 唯一决定。 -/
structure SwitchingUnique (N : ℕ) : Prop where
  uniq : ∀ a ∈ aSet N, ∀ pq₁ ∈ P11 N, ∀ pq₂ ∈ P11 N,
    (∃ m : ℕ, a = pq₁.1 * pq₁.2 * m ∧
      ∀ q : ℕ, q.Prime → q < pq₁.2 → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q pq₁.1 → ¬ q ∣ m) →
    (∃ m : ℕ, a = pq₂.1 * pq₂.2 * m ∧
      ∀ q : ℕ, q.Prime → q < pq₂.2 → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q pq₂.1 → ¬ q ∣ m) →
    pq₁ = pq₂

/-- **主定理**：在唯一性假设下，(17) 的左端恰是 `𝒜′` 的元素个数。

这不含 (17) 右端的第二重筛（`S(𝒜′;𝒫(N),N^{1/2})`）；后者在本编码下恒为 `0`（见文件头 M6），
故单列。 -/
theorem S11sumC_eq_card_APrime (N : ℕ) (h : SwitchingUnique N) :
    S11sumC N = (APrime N).card := by
  have hsum : S11sumC N = ((P11 N).sigma (fun pq =>
      siftedSw (AD (AD (aSet N) pq.1) pq.2) N pq.1 (pq.2 : ℝ))).card := by
    rw [S11sumC, Finset.card_sigma]
    exact Finset.sum_congr rfl (fun pq _ => rfl)
  have hcard : (APrime N).card = ((P11 N).sigma (fun pq =>
      siftedSw (AD (AD (aSet N) pq.1) pq.2) N pq.1 (pq.2 : ℝ))).card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    rcases x with ⟨⟨p₁, p₂⟩, b⟩
    rcases y with ⟨⟨p₁', p₂'⟩, b'⟩
    have h2 : b = b' := hxy
    have hxmem : (p₁, p₂) ∈ P11 N := (Finset.mem_sigma.mp hx).1
    have hymem : (p₁', p₂') ∈ P11 N := (Finset.mem_sigma.mp hy).1
    have hxsub : b ∈ siftedSw (AD (AD (aSet N) p₁) p₂) N p₁ (p₂ : ℝ) :=
      (Finset.mem_sigma.mp hx).2
    have hysub : b' ∈ siftedSw (AD (AD (aSet N) p₁') p₂') N p₁' (p₂' : ℝ) :=
      (Finset.mem_sigma.mp hy).2
    have hbS : b ∈ aSet N := by
      have hA : b ∈ AD (AD (aSet N) p₁) p₂ := ((mem_siftedSw).mp hxsub).1
      exact (AD_mem.mp (AD_mem.mp hA).1).1
    obtain ⟨mx, hmx, hcx⟩ := exists_factorization_of_mem_siftedSw hxmem hxsub
    obtain ⟨my, hmy, hcy⟩ := exists_factorization_of_mem_siftedSw hymem hysub
    have hmy' : b = p₁' * p₂' * my := h2 ▸ hmy
    have hq : (p₁, p₂) = (p₁', p₂') :=
      h.uniq b hbS (p₁, p₂) hxmem (p₁', p₂') hymem ⟨mx, hmx, hcx⟩ ⟨my, hmy', hcy⟩
    cases hq
    cases h2
    rfl
  rw [hsum, hcard]


/-! ## M6：(i)/(ii) 两种读法的等价（父 2026-12-12 裁决要求取证）

`main.tex:288` 定义 `S(𝒜;𝒫,z) = Σ_{a∈𝒜, (a,P(z))=1} 1` 是**对 `a` 求和**（(i) 读法），
故 `𝒜_{p₁p₂} = {a ∈ 𝒜 : p₁p₂ | a}` 是论文自己的写法。而父提出的 (ii) 读法
`{a/d : a ∈ 𝒜, d | a}`（「把已筛掉的素因子除出去」）与之**计数相等**：

`a ↦ a/(p₁p₂)` 在 `{a : p₁p₂ | a}` 上是单射，且对筛集里的 `q`（`q < p₂`、`(q,Np₁)=1`）
有 `q ∤ p₁`、`q ∤ p₂`，于是 `q | a ⟺ q | m`。所以两种读法给出同一个数，
左端**不会**因为取 (i) 而恒为 0 —— `p₂` 本身不在筛集里（`P(z)=∏_{p<z}`，严格小于，
`main.tex:286`），`p₁` 又因 `𝒫(Np₁)` 的互素条件被排除。下面的定理把这件事证成。 -/

/-- `𝒜_d` 的「除出去」版本（M6 的 (ii) 读法）：计数对象是 `a / d`。 -/
noncomputable def aDiv (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (A.filter (fun a => d ∣ a)).image (fun a => a / d)

/-- `aDiv` 的成员刻画。 -/
theorem mem_aDiv {A : Finset ℕ} {d m : ℕ} :
    m ∈ aDiv A d ↔ ∃ a, (a ∈ A ∧ d ∣ a) ∧ a / d = m := by
  simp [aDiv, Finset.mem_image, Finset.mem_filter]

/-- 筛集（水平 `p₂`、筛集 `𝒫(N p₁)`）里的素数都与 `p₁ p₂` 互素。 -/
theorem coprime_mul_of_mem_sieve {N p₁ p₂ q : ℕ} (hp₂ : p₂.Prime)
    (hq : q ∈ ((Finset.range ⌈(p₂ : ℝ)⌉₊).filter
      (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N ∧ Nat.Coprime q p₁))) :
    Nat.Coprime q (p₁ * p₂) := by
  obtain ⟨hqlt, hqP, _, _, hq1⟩ := Finset.mem_filter.mp hq
  have hqlt' : q < p₂ := by simpa [Nat.ceil_natCast] using hqlt
  have hne : q ≠ p₂ := by omega
  have hq2 : Nat.Coprime q p₂ := (Nat.coprime_primes hqP hp₂).mpr hne
  exact hq1.mul_right hq2

/-- **M6 的等价**：(i) 读法 `S(𝒜_{p₁p₂};𝒫(Np₁),p₂)` 与 (ii) 读法（对 `m = a/(p₁p₂)` 计数）
给出同一个数。 -/
theorem card_siftedSw_eq_card_aDiv {A : Finset ℕ} {N p₁ p₂ : ℕ}
    (_hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (_hlt : p₁ < p₂) (hcop : Nat.Coprime p₁ p₂) :
    (siftedSw (AD (AD A p₁) p₂) N p₁ (p₂ : ℝ)).card =
      ((aDiv (AD (AD A p₁) p₂) (p₁ * p₂)).filter (fun m : ℕ =>
        ∀ q ∈ ((Finset.range ⌈(p₂ : ℝ)⌉₊).filter
          (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N ∧ Nat.Coprime q p₁)), ¬ q ∣ m)).card := by
  set d := p₁ * p₂ with hd
  set sieve : Finset ℕ := ((Finset.range ⌈(p₂ : ℝ)⌉₊).filter
      (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N ∧ Nat.Coprime q p₁)) with hsieve
  set S : Finset ℕ := siftedSw (AD (AD A p₁) p₂) N p₁ (p₂ : ℝ) with hS
  have hdvd_a : ∀ a ∈ S, d ∣ a := by
    intro a ha
    obtain ⟨hA, _⟩ := (mem_siftedSw).mp ha
    have h1 : p₁ ∣ a := (AD_mem.mp (AD_mem.mp hA).1).2
    have h2 : p₂ ∣ a := (AD_mem.mp hA).2
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hsplit : ∀ a ∈ S, a = d * (a / d) := by
    intro a ha
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (hdvd_a a ha)).symm
  have hinj : Set.InjOn (fun a => a / d) ↑S := by
    intro a ha b hb hab
    rw [hsplit a ha, hsplit b hb]
    exact congrArg (fun x => d * x) hab
  have hset : S.image (fun a => a / d) =
      ((aDiv (AD (AD A p₁) p₂) d).filter (fun m => ∀ q ∈ sieve, ¬ q ∣ m)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨a, haS, hval⟩ := Finset.mem_image.mp hm
      have hd : d ∣ a := hdvd_a a haS
      have haAD : a ∈ AD (AD A p₁) p₂ := ((mem_siftedSw).mp haS).1
      have hsie : ∀ q ∈ sieve, ¬ q ∣ a := ((mem_siftedSw).mp haS).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine (mem_aDiv).mpr ⟨a, ⟨haAD, hd⟩, ?_⟩
        exact hval
      · intro q hq hqm
        apply hsie q hq
        rw [hsplit a haS, hval]
        exact dvd_mul_of_dvd_right hqm d
    · intro hm
      obtain ⟨hmain, hmsie⟩ := Finset.mem_filter.mp hm
      obtain ⟨a, haf, ham⟩ := (mem_aDiv).mp hmain
      obtain ⟨haAD, hd⟩ := haf
      refine Finset.mem_image.mpr ⟨a, ?_, ham⟩
      refine (mem_siftedSw).mpr ⟨haAD, ?_⟩
      intro q hq hqa
      have hqcop : Nat.Coprime q d := coprime_mul_of_mem_sieve hp₂ hq
      have hqm : q ∣ a / d := by
        have ha' : a = d * (a / d) := by
          rw [Nat.mul_comm]
          exact (Nat.div_mul_cancel hd).symm
        rw [ha', mul_comm d (a / d)] at hqa
        exact Nat.Coprime.dvd_of_dvd_mul_right hqcop hqa
      exact hmsie q hq (by rw [← ham]; exact hqm)
  rw [← Finset.card_image_of_injOn hinj, hset]

end Li2026