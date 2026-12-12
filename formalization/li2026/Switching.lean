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



/-! ## M6-bis：唯一性 `SwitchingUnique` 的两步分解（2026-12-12）

父的配方（`p₁ = minFac a`、`p₂` = 第二相异素因子）在**我们这套编码里不成立**：
本层筛集 `𝒫(N p₁)` 只排除 `q < p₂`、`q ≠ 2`、`(q,N)=1`、`(q,p₁)=1` 的素数，
所以 `m` 可以含 `2`（永不被筛），也可以含整除 `N` 的素数。具体反例（手工核对）：
* `N = 401`、`a = 70 = 5·7·2 = 401 − 331`（331 素数）、`(5,7) ∈ P11 401`（`401^{183/766} ≈ 4.19 ≤ 5`、`7 < √(401/5) ≈ 8.95`），
  `m = 2` 通过筛条件（`q < 7`、`q ≠ 2` 的素数只剩 `3`，`3 ∤ 2`），但 `minFac 70 = 2 ≠ 5`；
* `N = 318`、`a = 315 = 5·7·9 = 318 − 3`（3 素数、`3 ∣ N`）、`(5,7) ∈ P11 318`（`318^{183/766} ≈ 3.96 ≤ 5`、`7 < √(318/5) ≈ 7.97`），
  `m = 9` 通过筛条件（`3 ∣ N` 使 `q = 3` 不进筛集），但 `minFac 315 = 3 ≠ 5`。

所以「`p₁` = `a` 的最小素因子」这一步在本编码下是**假命题**，唯一性必须另找路。
本段做两件真事，把唯一性精确归约成**一个**未证子目标：

1. `switch_p2_unique`：**第二个素数唯一**——第一个素数相同时，`p₂` 由 `a` 唯一确定。
   交换论证：若 `p₂ < p₂'`，则 `p₂' ∣ m`，于是 `m' = p₂·(m/p₂')` 含 `p₂ < p₂'`；
   而 `p₂` 与 `N·p₁` 互素、`≠ 2`，被第二对的筛集排除。
2. `switchingUnique_of_p1_eq`：`SwitchingUnique N` 归约为「第一个素数唯一」。
   剩下的未证子目标就只剩它：`p₁ = p₁'`（需要 `p₁ ≠ 2` 的算术排除 + 分情形）。 -/

/-- 交换步：第一个素数相同 ⇒ 第二个素数相同（`main.tex:517` 窗口 + 筛集条件下）。 -/
theorem switch_p2_unique {N p₁ p₂ p₂' m m' : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₂' : p₂'.Prime)
    (hlt : p₁ < p₂) (hlt' : p₁ < p₂')
    (heq : p₁ * p₂ * m = p₁ * p₂' * m')
    (hN₂ : Nat.Coprime p₂ N) (hN₂' : Nat.Coprime p₂' N)
    (hsieve : ∀ q : ℕ, q.Prime → q < p₂ → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁ → ¬ q ∣ m)
    (hsieve' : ∀ q : ℕ, q.Prime → q < p₂' → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁ → ¬ q ∣ m')
    (hodd : p₂ ≠ 2) :
    p₂ = p₂' := by
  have hp₁pos : 0 < p₁ := by
    have h2 := hp₁.one_lt
    omega
  have h4 : p₂ * m = p₂' * m' := by
    apply Nat.mul_left_cancel hp₁pos
    rw [← mul_assoc, ← mul_assoc]
    exact heq
  rcases lt_trichotomy p₂ p₂' with h | h | h
  · exfalso
    have hd : p₂' ∣ p₂ * m := ⟨m', h4⟩
    rcases hp₂'.dvd_mul.mp hd with d1 | d2
    · have hEq : p₂ = p₂' := (hp₂.dvd_iff_eq hp₂'.ne_one).mp d1
      exact absurd (hEq ▸ h) (lt_irrefl p₂')
    · obtain ⟨k, hk⟩ := d2
      have hm' : m' = p₂ * k := by
        have h1 : p₂ * (p₂' * k) = p₂' * m' := by
          rw [hk] at h4
          exact h4
        have h2 : p₂' * (p₂ * k) = p₂' * m' := by
          rw [← h1]
          ring
        exact (Nat.mul_left_cancel hp₂'.pos h2).symm
      have hdiv : p₂ ∣ m' := ⟨k, hm'⟩
      have hc : Nat.Coprime p₂ p₁ := (Nat.coprime_primes hp₂ hp₁).mpr (by omega)
      exact hsieve' p₂ hp₂ h hodd hN₂ hc hdiv
  · exact h
  · exfalso
    have hd : p₂ ∣ p₂' * m' := ⟨m, h4.symm⟩
    rcases hp₂.dvd_mul.mp hd with d1 | d2
    · have hEq : p₂' = p₂ := (hp₂'.dvd_iff_eq hp₂.ne_one).mp d1
      exact absurd (hEq ▸ h) (lt_irrefl p₂)
    · obtain ⟨k, hk⟩ := d2
      have hm : m = p₂' * k := by
        have h1 : p₂ * m = p₂' * (p₂ * k) := by
          rw [hk] at h4
          exact h4
        have h2 : p₂ * m = p₂ * (p₂' * k) := by
          rw [h1]
          ring
        exact Nat.mul_left_cancel hp₂.pos h2
      have hdiv : p₂' ∣ m := ⟨k, hm⟩
      have hc : Nat.Coprime p₂' p₁ := (Nat.coprime_primes hp₂' hp₁).mpr (by omega)
      have hodd' : p₂' ≠ 2 := by
        have h2 := hp₁.two_le
        omega
      exact hsieve p₂' hp₂' h hodd' hN₂' hc hdiv

/-- **唯一性的归约**：只要「第一个素数由 `a` 唯一确定」，整条 `SwitchingUnique N` 就成立。 -/
theorem switchingUnique_of_p1_eq (N : ℕ)
    (hp1 : ∀ a ∈ aSet N, ∀ pq₁ ∈ P11 N, ∀ pq₂ ∈ P11 N,
      (∃ m : ℕ, a = pq₁.1 * pq₁.2 * m ∧
        ∀ q : ℕ, q.Prime → q < pq₁.2 → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q pq₁.1 → ¬ q ∣ m) →
      (∃ m : ℕ, a = pq₂.1 * pq₂.2 * m ∧
        ∀ q : ℕ, q.Prime → q < pq₂.2 → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q pq₂.1 → ¬ q ∣ m) →
      pq₁.1 = pq₂.1) :
    SwitchingUnique N := by
  refine ⟨?_⟩
  intro a _ pq₁ h₁ pq₂ h₂ hfac₁ hfac₂
  obtain ⟨m₁, ham₁, hs₁⟩ := hfac₁
  obtain ⟨m₂, ham₂, hs₂⟩ := hfac₂
  obtain ⟨⟨_, _⟩, hpr1, hpr2, hlt, hcop1, _, _⟩ := (mem_P11).mp h₁
  obtain ⟨⟨_, _⟩, hpr1', hpr2', hlt', hcop1', _, _⟩ := (mem_P11).mp h₂
  have hp1eq : pq₁.1 = pq₂.1 :=
    hp1 a ‹a ∈ aSet N› pq₁ h₁ pq₂ h₂ ⟨m₁, ham₁, hs₁⟩ ⟨m₂, ham₂, hs₂⟩
  have heq : pq₁.1 * pq₁.2 * m₁ = pq₁.1 * pq₂.2 * m₂ := by
    rw [← ham₁, ham₂, ← hp1eq]
  have hlt'' : pq₁.1 < pq₂.2 := by
    rw [← hp1eq] at hlt'
    exact hlt'
  have hN₂ : Nat.Coprime pq₁.2 N := by
    have h := hcop1.symm.coprime_dvd_right (dvd_mul_left pq₁.2 pq₁.1)
    exact h.symm
  have hN₂' : Nat.Coprime pq₂.2 N := by
    have h := hcop1'.symm.coprime_dvd_right (dvd_mul_left pq₂.2 pq₂.1)
    exact h.symm
  have hodd : pq₁.2 ≠ 2 := by
    have h2 := hpr1.two_le
    omega
  have hs₂' : ∀ q : ℕ, q.Prime → q < pq₂.2 → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q pq₁.1 → ¬ q ∣ m₂ :=
    fun q hq hqlt hq2 hqN hq1 => hs₂ q hq hqlt hq2 hqN (hp1eq ▸ hq1)
  have hp2eq : pq₁.2 = pq₂.2 :=
    switch_p2_unique hpr1 hpr2 hpr2' hlt hlt'' heq hN₂ hN₂' hs₁ hs₂' hodd
  exact Prod.ext hp1eq hp2eq


/-! ## M6-ter：`p₁ = p₁'`（唯一性最后一块，2026-12-12）

走的是**加强编码**路线（父给的二选一的第一条）：不改 `APrime` 的紧化，而是在现有编码里直接证
`p₁ = p₁'`。两个关键点：
1. 窗口条件排除 `p₁ = 2`：`p₁ = 2` ⇒ `p₂ ≥ 3` ⇒ `p₁p₂² ≥ 18`，而 `p₂ < √(N/p₁)` ⇒ `p₁p₂² < N` ⇒ `N ≥ 19`；
   再由 `N^{183/766} ≤ p₁ = 2` 与 `19 ≤ N` 得 `19^{183/766} ≤ 2`，两边取 `766` 次幂得 `19^{183} ≤ 2^{766}`，
   与 `2^{766} < 19^{183}` 矛盾（`norm_num` 直接判大整数）。
2. `p₁ ≠ p₁'` 的两支都用「`p₁`（或 `p₁'`）整除 `m'`（或 `m`）⇒ 撞另一对的筛集」。 -/

set_option maxRecDepth 100000 in
/-- `P11` 窗口里 `p₁ ≠ 2`（见上方论证）。 -/
theorem p11_p1_ne_two {N p₁ p₂ : ℕ} (hpq : (p₁, p₂) ∈ P11 N) : p₁ ≠ 2 := by
  intro htwo
  obtain ⟨⟨_, _⟩, hpr1, hpr2, hlt, _, hw1, hw2⟩ := (mem_P11).mp hpq
  have hp₂3 : (3 : ℝ) ≤ (p₂ : ℝ) := by
    have h : 3 ≤ p₂ := by omega
    exact_mod_cast h
  have hp₁2 : (p₁ : ℝ) = 2 := by exact_mod_cast htwo
  have hp₁pos : (0 : ℝ) < (p₁ : ℝ) := by rw [hp₁2]; norm_num
  have hsq : (p₂ : ℝ) ^ 2 < (N : ℝ) / (p₁ : ℝ) := by
    have h2 : (0 : ℝ) ≤ (p₂ : ℝ) := by positivity
    exact (Real.lt_sqrt h2).mp hw2
  have hmul : (18 : ℝ) < (N : ℝ) := by
    have h1 : (p₁ : ℝ) * (p₂ : ℝ) ^ 2 < (p₁ : ℝ) * ((N : ℝ) / (p₁ : ℝ)) :=
      mul_lt_mul_of_pos_left hsq hp₁pos
    have h2 : (p₁ : ℝ) * ((N : ℝ) / (p₁ : ℝ)) = (N : ℝ) :=
      mul_div_cancel₀ (N : ℝ) (ne_of_gt hp₁pos)
    have h3 : (9 : ℝ) ≤ (p₂ : ℝ) ^ 2 := by nlinarith
    nlinarith [h1, h2, h3, hp₁2]
  have hN19 : 19 ≤ N := by
    have h19 : (18 : ℕ) < N := by exact_mod_cast hmul
    omega
  have hmono : (19 : ℝ) ^ ((183 : ℝ) / 766) ≤ (N : ℝ) ^ ((183 : ℝ) / 766) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN19) (by norm_num)
  have hle : (19 : ℝ) ^ ((183 : ℝ) / 766) ≤ 2 := by
    have h2 : (N : ℝ) ^ ((183 : ℝ) / 766) ≤ (p₁ : ℝ) := hw1
    rw [hp₁2] at h2
    exact le_trans hmono h2
  have hbig : (2 : ℝ) ^ 766 < (19 : ℝ) ^ 183 := by
    have hbase : (2 : ℝ) ^ 38 < (19 : ℝ) ^ 9 := by norm_num
    have h1 : ((2 : ℝ) ^ 38) ^ 20 < ((19 : ℝ) ^ 9) ^ 20 :=
      pow_lt_pow_left₀ hbase (by positivity) (by norm_num : (20 : ℕ) ≠ 0)
    have e1 : (2 : ℝ) ^ 766 = ((2 : ℝ) ^ 38) ^ 20 * (2 : ℝ) ^ 6 := by
      rw [← pow_mul, ← pow_add]
    have e2 : (19 : ℝ) ^ 183 = ((19 : ℝ) ^ 9) ^ 20 * (19 : ℝ) ^ 3 := by
      rw [← pow_mul, ← pow_add]
    have h26 : (2 : ℝ) ^ 6 < (19 : ℝ) ^ 3 := by norm_num
    have s1 : (2 : ℝ) ^ 6 * ((2 : ℝ) ^ 38) ^ 20 < (19 : ℝ) ^ 3 * ((2 : ℝ) ^ 38) ^ 20 :=
      mul_lt_mul_of_pos_right h26 (by positivity)
    have s2 : (19 : ℝ) ^ 3 * ((2 : ℝ) ^ 38) ^ 20 < (19 : ℝ) ^ 3 * ((19 : ℝ) ^ 9) ^ 20 :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    calc (2 : ℝ) ^ 766 = (2 : ℝ) ^ 6 * ((2 : ℝ) ^ 38) ^ 20 := by rw [e1]; ring
      _ < (19 : ℝ) ^ 3 * ((2 : ℝ) ^ 38) ^ 20 := s1
      _ < (19 : ℝ) ^ 3 * ((19 : ℝ) ^ 9) ^ 20 := s2
      _ = (19 : ℝ) ^ 183 := by rw [e2]; ring
  have hpow : (19 : ℝ) ^ 183 ≤ (2 : ℝ) ^ 766 := by
    have h1 : ((19 : ℝ) ^ ((183 : ℝ) / 766)) ^ ((766 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((766 : ℕ) : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hle (by norm_num)
    have hcalc : ((19 : ℝ) ^ ((183 : ℝ) / 766)) ^ ((766 : ℕ) : ℝ) = (19 : ℝ) ^ 183 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 19),
        show (183 : ℝ) / 766 * ((766 : ℕ) : ℝ) = (183 : ℝ) from by norm_num]
      exact Real.rpow_natCast 19 183
    have h2 : (2 : ℝ) ^ ((766 : ℕ) : ℝ) = (2 : ℝ) ^ 766 := Real.rpow_natCast 2 766
    calc (19 : ℝ) ^ 183 = ((19 : ℝ) ^ ((183 : ℝ) / 766)) ^ ((766 : ℕ) : ℝ) := hcalc.symm
      _ ≤ (2 : ℝ) ^ ((766 : ℕ) : ℝ) := h1
      _ = (2 : ℝ) ^ 766 := h2
  exact (lt_irrefl ((2 : ℝ) ^ 766)) (lt_of_lt_of_le hbig hpow)

/-- `p₁ < p₁'` 不可能（`p₁' | a` ⇒ `p₁' | p₂` 或 `p₁' | m`，两支都撞第二对的筛集）。 -/
theorem no_p1_lt {N a p₁ p₂ p₁' p₂' m m' : ℕ}
    (hpq₁ : (p₁, p₂) ∈ P11 N) (hpq₂ : (p₁', p₂') ∈ P11 N)
    (ha : a = p₁ * p₂ * m) (ha' : a = p₁' * p₂' * m')
    (_hs₁ : ∀ q : ℕ, q.Prime → q < p₂ → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁ → ¬ q ∣ m)
    (hs₂ : ∀ q : ℕ, q.Prime → q < p₂' → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁' → ¬ q ∣ m')
    (hlt : p₁ < p₁') : False := by
  obtain ⟨⟨_, _⟩, hpr1, hpr2, hlt₂, hcop₁, _, _⟩ := (mem_P11).mp hpq₁
  obtain ⟨⟨_, _⟩, hpr1', hpr2', hlt₂', _, _, _⟩ := (mem_P11).mp hpq₂
  have hodd1 : p₁ ≠ 2 := p11_p1_ne_two hpq₁
  have hcopp₁ : Nat.Coprime p₁ N := by
    have h := hcop₁.symm.coprime_dvd_right (dvd_mul_right p₁ p₂)
    exact h.symm
  have hcop11' : Nat.Coprime p₁ p₁' := (Nat.coprime_primes hpr1 hpr1').mpr (by omega)
  have hp₁ltp₂' : p₁ < p₂' := by omega
  have hd : p₁' ∣ p₁ * p₂ * m := by
    have h : p₁' ∣ a := ⟨p₂' * m', by rw [ha']; ring⟩
    rwa [ha] at h
  have hd2 : p₁' ∣ p₁ * (p₂ * m) := by rwa [mul_assoc] at hd
  rcases hpr1'.dvd_mul.mp hd2 with e1 | e2
  · have hEq : p₁ = p₁' := (hpr1.dvd_iff_eq hpr1'.ne_one).mp e1
    omega
  · rcases hpr1'.dvd_mul.mp e2 with f1 | f2
    · -- p₁' = p₂
      have hEq2 : p₂ = p₁' := (hpr2.dvd_iff_eq hpr1'.ne_one).mp f1
      have h5 : p₂' * m' = p₁ * m := by
        have h : p₁ * p₂ * m = p₂ * p₂' * m' := by
          rw [← ha, ha', ← hEq2]
        have h' : p₂ * (p₁ * m) = p₂ * (p₂' * m') := by
          rw [show p₂ * (p₁ * m) = p₁ * p₂ * m from by ring, h]
          ring
        exact (Nat.mul_left_cancel hpr2.pos h').symm
      have hd3 : p₂' ∣ p₁ * m := ⟨m', h5.symm⟩
      rcases hpr2'.dvd_mul.mp hd3 with g1 | g2
      · have hEq3 : p₁ = p₂' := (hpr1.dvd_iff_eq hpr2'.ne_one).mp g1
        omega
      · obtain ⟨k, hk⟩ := g2
        have hm' : m' = p₁ * k := by
          have h6 : p₂' * m' = p₂' * (p₁ * k) := by
            rw [h5, hk]
            ring
          exact Nat.mul_left_cancel hpr2'.pos h6
        exact hs₂ p₁ hpr1 hp₁ltp₂' hodd1 hcopp₁ hcop11' ⟨k, hm'⟩
    · -- p₁' | m
      obtain ⟨k, hk⟩ := f2
      have h6 : p₁ * p₂ * k = p₂' * m' := by
        have h : p₁ * p₂ * (p₁' * k) = p₁' * p₂' * m' := by
          rw [← ha', ha, hk]
        have h7 : p₁' * (p₁ * p₂ * k) = p₁' * (p₂' * m') := by
          rw [show p₁' * (p₁ * p₂ * k) = p₁ * p₂ * (p₁' * k) from by ring, h]
          ring
        exact Nat.mul_left_cancel hpr1'.pos h7
      have hd4 : p₁ ∣ p₂' * m' := ⟨p₂ * k, by rw [← h6]; ring⟩
      rcases hpr1.dvd_mul.mp hd4 with g1 | g2
      · have hEq3 : p₂' = p₁ := (hpr2'.dvd_iff_eq hpr1.ne_one).mp g1
        omega
      · exact hs₂ p₁ hpr1 hp₁ltp₂' hodd1 hcopp₁ hcop11' g2

/-- `p₁ = p₁'`：两个窗口对给出同一个 `a` 的分解（满足各自筛集条件）⇒ 第一个素数相同。 -/
theorem p1_eq_of_pairs {N a p₁ p₂ p₁' p₂' m m' : ℕ}
    (hpq₁ : (p₁, p₂) ∈ P11 N) (hpq₂ : (p₁', p₂') ∈ P11 N)
    (ha : a = p₁ * p₂ * m) (ha' : a = p₁' * p₂' * m')
    (hs₁ : ∀ q : ℕ, q.Prime → q < p₂ → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁ → ¬ q ∣ m)
    (hs₂ : ∀ q : ℕ, q.Prime → q < p₂' → q ≠ 2 → Nat.Coprime q N → Nat.Coprime q p₁' → ¬ q ∣ m') :
    p₁ = p₁' := by
  rcases lt_trichotomy p₁ p₁' with h | h | h
  · exfalso
    exact no_p1_lt hpq₁ hpq₂ ha ha' hs₁ hs₂ h
  · exact h
  · exfalso
    exact no_p1_lt hpq₂ hpq₁ ha' ha hs₂ hs₁ h

/-- **唯一性（已证）**：`SwitchingUnique N` 不再是假设。 -/
theorem switchingUnique_holds (N : ℕ) : SwitchingUnique N := by
  refine switchingUnique_of_p1_eq N ?_
  intro a _ pq₁ h₁ pq₂ h₂ hf₁ hf₂
  obtain ⟨m₁, ham₁, hs₁⟩ := hf₁
  obtain ⟨m₂, ham₂, hs₂⟩ := hf₂
  exact p1_eq_of_pairs h₁ h₂ ham₁ ham₂ hs₁ hs₂

end Li2026