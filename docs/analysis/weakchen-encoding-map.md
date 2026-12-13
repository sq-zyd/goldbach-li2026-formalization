# 编码对齐表：Li 2026 Thm 1.1 ⇒ 平台冻结命题（A2）

- 论文：Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*，arXiv v4 = 期刊版（逐字一致）
- 本地源码：`C:\Users\zyd\goldbach\papers\li2026-src\main.tex`
- Lean 文件：`C:\Users\zyd\goldbach\goldbach-work\lean\Conjectures\Goldbach\Li2026PaperImpliesFrozen.lean`
- 编译：`lake env lean lean\Conjectures\Goldbach\Li2026PaperImpliesFrozen.lean`（exit code 见文末「编译记录」）
- 本文件证明的是**蕴含式** `paperThm → Frozen`，`paperThm` 是假设，不是论文本身。

---

## 0. 对象总表

| 论文对象 | 论文位置 | Lean 名字 | 备注 |
|---|---|---|---|
| `D_{1,2}(N) = \|{p : p ≤ N, N−p = P₂}\|` | 式 (1)，main.tex:97 | `Li2026.W N` | `W` 用 `Finset.range (N+1)` + 显式 `∃ r q` 表示 |
| `C(N) = ∏_{p∣N, p>2} (p−1)/(p−2) · ∏_{p>2}(1 − 1/(p−1)²)` | 式 (3)，main.tex:106 | `Li2026.theta N` | 第二个乘积 = `ChenCore.twinConst` |
| `C_2 = 2∏_{p>2}(1 − 1/(p−1)²)` | 式 (6)，main.tex:143 | （本文件不直接用） | 注意 `C(N)` 用的是它的一半 |
| `D_{1,2}(N) ⪆ 1.9728 · C(N)N/(log N)²` | Thm 1.1，main.tex:115–119 | `Li2026.paperThm` | `⪆` ⇒ `∀ᶠ N in atTop` |
| 冻结命题 `(1.9728 − ε)·C(N)N/(log N)² ≤ W(N)` | 平台冻结文本 | `Li2026.Frozen` | `1.9728 = 1233/625` |
| 蕴含 | 本轮段 A 目标 | `Li2026.paper_implies_frozen` | 无 sorry / 无 axiom |

---

## 1. `D_{1,2}(N)` ↔ `W N`

论文式 (1)：`D_{1,2}(N) = |{p : p ⩽ N, N−p = P_2}|`，其中 `P_2` 表示**至多两个素因子（计重数）**的数。

Lean：

```lean
noncomputable def W (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun p : ℕ =>
    p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q)).card
```

逐条对应：

1. **集合范围**：论文 `p ⩽ N` ↔ Lean `p ∈ Finset.range (N+1)`，即 `p ≤ N`。
   `p = N` 不会入选：`N = p + r*q` 且 `q.Prime`（`q ≥ 2`）迫使 `r*q = 0`，与 `r ≥ 1`、`q ≥ 2` 矛盾。
2. **`N−p = P_2` 的展开**：`P_2 ⊇ P_1`，故分两支
   - `r = 1`：`N − p = q`，`q` 素数（P₁ 支）；
   - `r` 素数：`N − p = r·q`，两素因子（P₂ 非 P₁ 支），重数允许 `r = q`（即 `N−p = q²` 也计入 —— 论文 P₂ 计重数，这是**必须**的）。
   `r ≤ q` 只是把 `r·q` 的两种因子顺序归一化，保证写法唯一；因为判定的是 `filter`（集合成员关系）而**不是**计数重数，`r ≤ q` 不影响集合本身。
3. **至多差 1 个元素（`p = N−1`）**：若按某些文献 `P_2` 理解为「至多两个素因子」，则 `N−p = 1`（素因子 0 个）也属 `P_2`，于是 `p = N−1`（当 `N−1` 素时）应计 1 个；而 Lean 的 `∃ r q, q.Prime ∧ N = p + r*q` 要求 `N−p ≥ 2`，**排除**了 `p = N−1`。
   ⇒ `|W N − D_{1,2}(N)| ≤ 1`，方向是 `W ≤ D_{1,2}`。这一项被 `ε·theta N → ∞` 吸收（`theta N ~ N/log²N` 无界），因此对 `∀ᶠ` 结论无影响。此即「至多差 1 个元素」的出处。
   若论文的 `P_2` 取「恰好两个素因子」，则该支原本就不含 `p = N−1`，两者集合**完全相等**；两种读法都不影响 `paper_implies_frozen`（`paperThm` 是假设，`W` 是两端共用的同一对象）。
4. **仓库里另有 `ChenCore.goodCount`**（`Core.lean:32-37`），用 `Icc 2 (N−2)` 且要求 `q < r` **严格** —— 它把 `N−p = q²` 排除在外，是**更小**的集合，为 1973 年 Chen 常数那条定理服务。本文件的 `W` 按平台冻结命题/论文用 `r ≤ q`，**不能**与 `goodCount` 互换（会漏掉平方型 `N−p=q²`）。

---

## 2. `C(N) N/(log N)²` ↔ `theta N`

```lean
noncomputable def theta (N : ℕ) : ℝ :=
  ChenCore.twinConst *
    (N.primeFactors.filter (fun l => 2 < l)).prod (fun l => ((l : ℝ) - 1) / ((l : ℝ) - 2)) *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2
```

逐因子：

| 论文因子 | Lean | 说明 |
|---|---|---|
| `∏_{p>2}(1 − 1/(p−1)²)` | `ChenCore.twinConst` | `Core.lean:51`：`∏' p : Nat.Primes, if 2 < (p:ℕ) then (1 − 1/(((p:ℕ):ℝ)−1)^2) else 1`；`if` 把 `p=2` 的因子改成 1（否则 `p=2` 会给出因子 `0`），故**恰是** `∏_{p>2}`。数值 `0.6601618158…` |
| `∏_{p∣N, p>2} (p−1)/(p−2)` | `(N.primeFactors.filter (fun l => 2 < l)).prod (fun l => (l−1)/(l−2))` | `Nat.primeFactors` = 相异素因子集合，正好是 `p ∣ N`（无重数），`2 < l` 对应 `p > 2` |
| `N` | `(N : ℝ)` | |
| `(log N)²` | `(Real.log (N : ℝ))^2` | |

- `base` 与 `C₂` 的区别：论文行 143 的 `C_2 = 2∏_{p>2}(1−1/(p−1)²) = 1.3203236…`，而 `C(N)`（行 106）用的是乘积本身 `0.6601618…`，即 `C₂/2`。冻结命题里 `theta` 的常数必须是 `C₂/2 = 0.66016…`，故取 `ChenCore.twinConst`（`twinConst = 0.66016…`，`ChenCore.twinConst_ge_half : 1/2 ≤ twinConst`、`twinConst_le_one`、`twinConst_pos` 均已在仓库证毕）。
- `theta ≥ 0`（`theta_nonneg`）：`twinConst_pos` + 每因子 `(l−1)/(l−2) ≥ 0`（`l > 2` ⇒ `(l:ℝ) ≥ 3` ⇒ 分子 `≥ 0`、分母 `> 0`）+ `N ≥ 0` + `(log N)² ≥ 0`。**没有**一处在 `sorry`，也**没有**新 axiom。这一步是真引理，不是假设。
- 交叉核对引理：`theta_eq_mainScale : theta N = ChenCore.mainScale N 1`（`Nat.totient_one`、`Nat.mul_one` 化简），证明本文件 `theta` 与仓库已有 `mainScale N 1`（= `singularFactor N 1 · N/(1·log²)`）逐字一致。

---

## 3. `⪆` ↔ `∀ᶠ`；`N` 的范围

- 论文 `⪆` 未给形式定义，语义是「对充分大的（偶数）`N`」。Lean 取

  ```lean
  def paperThm : Prop := ∀ᶠ N : ℕ in atTop, Even N → (19728/10000 : ℝ) * theta N ≤ (W N : ℝ)
  def Frozen : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (1233/625 - ε) * theta N ≤ (W N : ℝ)
  ```

  即 `⪆` ⇒ `atTop` 上的 `∀ᶠ`。
- 阈值的两种写法等价（已证，不是假设）：
  - `frozen_iff_threshold : Frozen ↔ ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, Even N → …`
  - `paperThm_iff_threshold : paperThm ↔ ∃ N₀, ∀ N ≥ N₀, Even N → …`
  这对应论文「存在 `N₀ = N₀(常数, ε)`」的口径；平台冻结命题给显式 `N₀` 时同样落在这一形式内。
- 「偶数」：论文 `N` 充分大**偶数** ↔ `Even N`；`atTop` 吸收了 `N ≤ N₀` 与小 `N` 的边界（`N=0,1` 时 `Real.log 0 = Real.log 1 = 0`，Lean 中 `x/0 = 0`，`theta 0 = theta 1 = 0`，不影响 `∀ᶠ` 结论）。

---

## 4. 常数 `1233/625 = 1.9728` 的精确性

- `19728/10000 = 1.9728`；约分：`19728 = 8·2466 = 16·1233`，`10000 = 16·625`，故 `19728/10000 = 1233/625` **在 ℚ（进而在 ℝ）上精确相等**，交叉乘：`19728·625 = 12 330 000 = 10000·1233`。
- Lean 中 `paper_implies_frozen` 用 `have hconst : (19728/10000 : ℝ) = 1233/625 := by norm_num` 关掉常数差，**不引入任何数值近似**。
- 参与比较的只有两件事：`hconst`（常数相等）与 `theta_nonneg`（非负）。`(1233/625 − ε)·θ ≤ (1233/625)·θ` 等价于 `0 ≤ ε·θ`，故 `ε` 松弛**只会弱化**命题 —— 方向正确（冻结 ⇐ 论文）。

---

## 5. 本对齐表未覆盖 / 存疑

1. **`P_2` 的语义**（「至多 2 个素因子」vs「恰好 2 个」）决定 `p = N−1` 是否计入 `D_{1,2}`；本对齐记录「至多差 1」，未在 Lean 里证 `|W − D| ≤ 1`（`D` 未独立编码，且不需要）。
2. **`Q` 记号**（父级提到的 `Q`/`P₂` 对比）：论文 §1 未引入 `Q`，正文只有 `P_r`；若指 Chen 筛里的 `Q`（sifting 参数）则属 §4 证明内部量，与冻结命题的编码无关 —— 本表按「`Q` 不存在于式 (1)」处理，如平台文本另有 `Q` 定义需再核。
3. **冻结命题的 `theta` 是否逐字等于本文件 `theta`**：本文件按父级给的公式 + 仓库 `twinConst` 编码；平台若把 `base` 写成显式有理数（如 `6601618/10000000`）或把 `theta` 写成 `C₂/2` 形式，需人工替换一次，蕴含证明结构不变（只需一个新的 `base = twinConst` 引理）。
4. **`theta` 的显式常数**：`ChenCore.twinConst` 是无穷乘积（`∏'`），仓库证明它 `≥ 1/2`、`≤ 1`、`> 0`，但**没有**给出与 `0.6601618…` 的数值匹配；冻结命题若要求具体数值常数，需要另做有理数区间估计。
5. **`N₀` 的显式值**：论文 Thm 1.1 不给 `N₀`，本文件用 `∃ N₀` 形式；平台冻结命题若给显式 `N₀`，则 `Frozen` 需改成带 `N₀` 的版本（仍可证，阈值引理已备好）。
6. **论文 §4 的全部内容**（S1/S2 的 Buchstab 分解、S3 双筛上界、H/h 数值表、`4D ≥ 7.8912` 合成、`ϑ_{1/500} = 19101/32000`、`k = 12.3`、`1/11.49` 等）**完全未进入**本文件：`paperThm` 把它们整体当作假设。段 A 只回答「论文 ⇒ 冻结」的形式蕴含，不回答论文本身的正确性。
7. **`Even N` 与论文的 `N` 为偶数**：`Even 0` 为真，`atTop` 已排除小 `N`；不受影响。
8. **「至多差 1」的吸收论证**未形式化（只做人读论证）：严格做法需要 `theta N → ∞` 或 `ε·theta N ≥ 1` 对充分大 `N`（由 `N/log²N → ∞` 可得），本文件不需要它，因为 `W` 是两端同一个对象。

---

## 6. 编译记录与踩坑

### 编译记录（2026-12-12）

| 项 | 结果 |
|---|---|
| 依赖 `ChenCore` olean | 先 `lake build Conjectures.Goldbach.ChenProgressionsNThirtieth.Core`（21s，18251 jobs，成功）得到 `Conjectures.Goldbach.ChenProgressionsNThirtieth.Core` 的 olean（此前 `.lake/build/lib/lean/Conjectures/Goldbach/` 下只有 `VonMangoldt`，未编译过） |
| 主文件检查 | `lake env lean Conjectures\Goldbach\Li2026PaperImpliesFrozen.lean`（**工作目录 `goldbach-work\lean`**）→ exit 0，无 warning（无 sorry） |
| 公理审计 | 临时副本尾部加 `#print axioms`：`paper_implies_frozen` / `theta_nonneg` / `theta_eq_mainScale` / `frozen_iff_threshold` / `paperThm_iff_threshold` 均为 `[propext, Classical.choice, Quot.sound]` —— 无 `sorryAx`、无新 axiom |
| `sorry` | 源码中 0 处（唯一一次出现是文件头注释里的英文说明） |
| 编码 | 两个文件均 UTF-8 **无 BOM**（首字节 `2f 2d 21` / `23 20`） |

### 踩过的坑

1. **`lake env` 必须在 `C:\Users\zyd\goldbach\goldbach-work\lean` 下运行**。在 `goldbach-work` 下跑 `lake env lean lean\Conjectures\...` 会得到 `unknown module prefix 'Mathlib'`（该目录没有 `lakefile.toml`，`lake env` 拿不到 Mathlib 搜索路径）。正确命令：`cd goldbach-work\lean` 再 `lake env lean Conjectures\Goldbach\<File>.lean`。
2. **`lake`/`lean` 不在默认 PATH**：需要 `$env:Path += ";$env:USERPROFILE\.elan\bin"`，仅加 Git 的 cmd 不够。
3. **模块文档注释 `/-! ... -/` 必须放在 `import` 之后**，否则报 `invalid 'import' command, it must be used in the beginning of the file`（`/-!` 是一条 command）。
4. **`import` 只认 olean**：`Conjectures.Goldbach.ChenProgressionsNThirtieth.Core` 没编译过就必须先 `lake build <模块名>`，否则 `unknown module prefix`/`unknown module`。
5. **`Finset.filter` 里含 `∃ r q : ℕ, ...` 无 `DecidablePred` 实例**（ℕ 上带界搜索 Lean 不知道），`W` 必须写成 `noncomputable def W ... := by classical exact ...`（照抄仓库 `ChenCore.goodCount` 的写法）。
6. **`ChenCore.twinConst` 的 `if 2 < p then … else 1` 是必需的**：直接写 `∏_{p}` 会把 `p = 2` 的因子算成 `1 − 1/1 = 0`，整个乘积为 0；`if` 把 `p=2` 的因子换成 1，才等于论文的 `∏_{p>2}`。
7. **PowerShell 无 heredoc**（`python - <<'PY'` 会解析报错）：写多行 UTF-8 文件用 write 工具或 `[System.IO.File]::WriteAllText(..., UTF8Encoding($false))`。
8. 后台 job 里 `2>&1 | Select-Object -Last n; echo "EXIT=$LASTEXITCODE"` 的 **job 状态是 echo 的 0**，真实 exit code 要看 `EXIT=` 那行。

---

## 7. §4 的十五个筛和 `S₁ … S₁₅`（定义层对照）

`main.tex:573-577` 的合成是 `4D_{1,2}(N) ≥ 3S₁+S₂+S₈+S₉+S₁₀ − (2S₃+S₄+S₅+S₆+S₇+2S₁₁+S₁₂+S₁₃+S₁₄+S₁₅)`；各 `S_i` 的**求和定义**来自 Lemma `l31`（`main.tex:291-310`），**数值**来自 §4 的估计。按父 agent 2026-12-12 的决定：**S₁、S₂ 已有定义（`Interface.S1of`/`S2of`），S₃…S₁₅ 保持参数**。论文自引编号只有少数在正文里出现（(15) 指 `main.tex:394` 的 S₃ 展开、(32) 指 `main.tex:555-556` 的 Harman 换序，见 `main.tex:398`/`558`；(9)--(34) 的逐式对应未逐一核对），本表一律以**行号**为准。

| 项 | 求和定义（`l31`） | 数值估计（§4） | 形态 | 将来若要定义应怎么写 |
|---|---|---|---|---|
| `S₁` | `main.tex:294`；展开 `main.tex:361-364` | 下界 `12.902021`（`main.tex:385`） | 单一筛计数 | **已做**：`S1of N = S_R (aSet N) N (N^{100/1149})`（`Interface.S1of`），`S1of_eq_sum_indicator` |
| `S₂` | `main.tex:294`；展开 `main.tex:367-369` | 下界 `6.533916`（`main.tex:389`） | 单一筛计数 | **已做**：`S2of N = S_R (aSet N) N (N^{50/309})`（`Interface.S2of`），`S2of_eq_sum_indicator` |
| `S₃` | `main.tex:295`；展开 `main.tex:394-396` | 上界 `10.436523`（`main.tex:405`） | 上界；**两种估计取 min**（Buchstab+Lichtman vs Chen 双筛，`main.tex:399-404`，`k=12.3`） | `∑_{N^{100/1149} ≤ p < N^{25/128}, (p,N)=1} S_R(𝒜_p;𝒫(N),N^{100/1149})`；两种估计各写一条 `≤`，再用 `min_le`/`le_min` 合成 |
| `S₄` | `main.tex:296` | 上界 `3.311305`（`main.tex:485`） | 上界；min（`main.tex:482-484`） | `∑_{N^{25/128} ≤ p < N^{1/4}, (p,N)=1} S_R(𝒜_p;𝒫(N),N^{100/1149})`（窗口终点 `N^{1/4}=N^{32/128}`） |
| `S₅` | `main.tex:297` | 上界 `0.272301`（`main.tex:488`） | 上界；min（`main.tex:486-487`） | `∑_{N^{1/4} ≤ p < N^{57/224}, (p,N)=1} S_R(𝒜_p;𝒫(N),N^{100/1149})` |
| `S₆` | `main.tex:298` | 上界 `5.259433`（`main.tex:498`） | 上界；经典线性筛 | `∑_{N^{57/224} ≤ p < N^{1/3}, (p,N)=1} S_R(𝒜_p;𝒫(N),N^{100/1149})` |
| `S₇` | `main.tex:299` | 上界 `2.659313`（`main.tex:492`） | 上界；min（`main.tex:489-491`） | `∑_{N^{25/128} ≤ p < N^{1/2−3/11.49}, (p,N)=1} S_R(𝒜_p;𝒫(N),N^{100/1149})` |
| `S₈` | `main.tex:300` | 下界 `2.421452`（`main.tex:505`） | 下界；双筛 | `∑_{N^{100/1149} ≤ p₂ < p₁ < N^{50/309}, (p₁p₂,N)=1} S_R(𝒜_{p₁p₂};𝒫(N),N^{100/1149})` |
| `S₉` | `main.tex:301` | 下界 `1.382532`（`main.tex:509`） | 下界；双筛 | 同形，窗口 `N^{100/1149} ≤ p₂ < N^{50/309} ≤ p₁ < N^{25/128}`（`main.tex:301`） |
| `S₁₀` | `main.tex:302` | 下界 `0.960457`（`main.tex:512`） | 下界；双筛 | 同形，窗口 `N^{100/1149} ≤ p₂ < N^{50/309} < N^{25/128} ≤ p₁ < N^{1/2−3/11.49}`（`main.tex:302`） |
| `S₁₁` | `main.tex:303`；定义 `main.tex:516-518`；`𝒜′` 见 `main.tex:519-521`；展开 `main.tex:524-529` | 上界 `1.30656`（`main.tex:536`），经 `G₁ < 6.06932`（`main.tex:543`） | 上界；**Chen 转换（switching）** | `∑_{N^{1/2−3/11.49} ≤ p₁ < p₂ < (N/p₁)^{1/2}, (p₁p₂,N)=1} S_R(𝒜′_{p₁p₂};𝒫(Np₁),p₂)`，`𝒜′` 按 `main.tex:520-521` 编码（`m` 的素因子 `> p₂` 或 `= p₁`） |
| `S₁₂` | `main.tex:304` | 上界 `3.912436`（`main.tex:548`） | 上界；switching | 同形，窗口 `N^{100/1149} ≤ p₁ < N^{1/3} ≤ p₂ < (N/p₁)^{1/2}` |
| `S₁₃` | `main.tex:305` | 上界 `2.835087`（`main.tex:550`） | 上界；switching | 同形，窗口 `N^{50/309} ≤ p₁ < N^{1/2−3/11.49} ≤ p₂ < (N/p₁)^{1/2}`，内层水平 `(N/p₁p₂)^{1/2}` |
| `S₁₄` | `main.tex:306` | 上界 `0.193502`（`main.tex:563`） | 上界；**Harman**（`min` 两支 + Lemma `l21` r=4） | `∑_{N^{100/1149} ≤ p₄<p₃<p₂<p₁<N^{50/309}, (p₁p₂p₃p₄,N)=1} S_R(𝒜_{p₁p₂p₃p₄};𝒫(N),p₃)`（`main.tex:555-556` 换序成 `p₄` 后用 `l21`） |
| `S₁₅` | `main.tex:307` | 上界 `0.183611`（`main.tex:570`） | 上界；Harman | 同形，窗口 `N^{100/1149} ≤ p₁<p₂<p₃<N^{50/309} ≤ p₄ < N^{1/2−2/11.49}·p₃^{-1}`，内层水平 `p₂`（`main.tex:307`） |

两点备注：（i）`l31` 的等式末尾带 `O(N^{10.49/11.49})`（`main.tex:308`）；我们的 `Interface.L31Combination` 没有这一项，它只能由 `(1+o(1))` 因子吸收——这一点在 `External.lean` 的 `Thm11Inputs` 里也未显式出现，属于「本文未编码」项（§5 第 6 条的延伸）。（ii）`S₁₁` 的 `𝒫(Np₁)` 与窗口里 `(p₁p₂,N)=1` 说明 `l31` 的每个和都要求素数因子与 `N` 互素，这正是 `NumericEvaluations` 只作为参数的前提。

## 7-bis. (16) 的 `k` 依赖与数值复现（**第三版，2026-12-13；最终以本版为准**）

**论文原文**：`main.tex:401` 写 `min_{11.49 ≤ k ≤ 500}`，`main.tex:406` 说 “we choose `k = 12.3`”，
`main.tex:407` 说这些常数值 “by numerical calculations”。`main.tex:161` 对 `ϑ₁` 只说
“similar to those in [Lichtman3]”；Lichtman3（arXiv:2309.08522v1, `prop:piecewiseeta`）给显式
`ϑ₃`（见 `lab/lichtman-theta-extract.md` §5 与 `Conjectures/Goldbach/Li2026/LichtmanTheta.lean`）。

**第三版主表**（`lab/s3-attrib.py` + `lab/s3-numeric-check-v4.py`；`(2/e^γ)∫_{1/11.49}^{25/128} min(branch1, min_k branch2) dt₁`）：

| 口径 | 收敛值（Richardson） | 与论文 10.436523 |
|---|---|---|
| 单点 `k = 12.3`（论文自选） | **10.4366643** | +0.0001413（0.0014%） |
| 真 `min`, `k ∈ [11.49, 13]`（200 点） | **10.4361119** | −0.0004111（**成立**） |

**`H`/`h` 读法的带宽**（h=5e-4, k=12.3）：分段常数 10.4365861 / 线性插值 10.4356952 /
取左端点 10.4346488 ⇒ **±0.0009**，论文常数在带内。求积点数 `nt=48…128`、`m2=m3=16…40`
到 1e-6 不变。

**结论（形式化口径，现行）**：
1. (16) 的常数在数值上成立：`k=12.3` 口径差 0.0014%，真 `min` 口径低 0.0004；
2. `k` 作为**参数**即可（`S3ExpansionCop.S3ofC_eq_expansion` 里 `k : ℝ` 是变量，假设 `11.49 ≤ k`），不取 `sInf`；
3. `S3BoundExpr.s3integrand` 的 `ϑ` 已换成 `LichtmanTheta.theta3`（`branch1` 用 `theta3 t (1/11.49) (1/11.49)`，`branch2` 用 `theta3 t (1/k) (1/k)` 与 `theta3 t t₂ (1/k)`），与本节口径一致；
4. `S3Certificate.integral_le` 的数值义务：**数值上成立（0.0014%），严格化待做**（区间算术；`H`/`h` 取下界）。

**v1/v2 作废记录（教训）**：v1（`s3-numeric-check.py`）把 `F`、`f` 分两个顺序循环递推，
`F(u>5)` 被算成 ≈ `5.009/u` 假象 ⇒「`ϑ≡1/2` → 10.4650、差 0.27%」「`k≤500` 发散 −123.38」
全部作废。v2（`s3-numeric-check-v3.py`）联立解时滞系统（`F(2)=1.78107`、`f(3)=0.823030` 精确），
但**先推进后写值**，节点存 `F(u+h)`（误差 `h·f(u−1)/u`，实测 `2.117·h`），且 `k` 网格太粗
（`[11.49,500]` 里 <13 只有 2 点）⇒ 10.4376 是偏移假象。详见 `lab/s3-numeric-check.md` §6–§7。

## 8. `(a,N)=1` 偏差与处置（**已确认口径**：2026-12-12 父 agent 裁决「选 2」）

读 `main.tex:274-310` 后核对，发现我们的 `S_N`/`S_R` 与论文的 `S(𝒜;𝒫(N),z)` 曾有一处**集合级**偏差：

- 论文 `main.tex:277`：`𝒜 = {N − p : p ≤ N}`（原文没写"p 素数"，按 Goldbach 语境读作素数；我们的 `Setup.aSet` 只取素数，见 §1）
- `main.tex:281`：`𝒫 = {p : (p,2)=1}` = 奇素数 —— 与 `PrimorialOdd` 一致 ✔
- `main.tex:282`：`𝒫(q) = {p ∈ 𝒫 : (p,q)=1}`
- `main.tex:286`：`P(z) = ∏_{p∈𝒫, p<z} p`（对所有奇素数，**不依赖 N**）
- `main.tex:288`：`S(𝒜;𝒫,z) = Σ_{a∈𝒜, (a,P(z))=1} 1` —— **只有** `(a,P(z))=1`，**没有** `(a,N)=1`

旧口径是 `SieveReal.S_N A N z = #{a∈A : (a,P(z))=1 ∧ (a,N)=1}`，**多一个 `(a,N)=1`**。对 `𝒜 = aSet N` 的后果：`gcd(N−p, N) = gcd(p, N)`，故被 `(a,N)=1` 多剔掉的恰好是 `{N−p : p 素数, p | N}` 这些元素（≤ `ω(N)` 个；p=2 时即 `N−2`：因 `P(z)` 只含奇素数，它在论文里**永远**不被筛掉，在旧口径里总被剔）。所以**旧口径 `S_N_withN ≤` 论文的 `S`，差 ≤ `ω(N)` 个元素**——相对 `N/log²N` 是 `o(1)`，但是真实的集合级偏差，不是 0。**注意：本次是改定义往论文靠，不是偷偷放宽**——冻结命题里的 `W` 本来就数 `N−p`（`p` 素数、`N−p` 是 P₂），不带 `(N−p,N)=1`，所以 288 行口径才是与 `W` 同层的那一个。

**裁决（2026-12-12，父 agent，选 2）**：按 `main.tex:288` 去掉 `(a,N)=1`。

- `SieveReal.S_N A _N z := S A z`、`S_R A _N z := #{a∈A : (a,P(z))=1}`（`_N` 只保留作论文 `𝒫(N)` 的记法镜像）；论文 `main.tex:288` 的 `S` 就是它们。
- 旧定义**改名保留**：`S_N_withN` / `S_R_withN`，注释「旧口径，保留用于差分与回滚」；`S_N_withN_eq_filter` 记录旧口径 = 对 `{a : (a,N)=1}` 的子集筛。
- 等式因此成立：`S1of_eq_paper_S1 : S1of N = (S (aSet N) ⌈N^{100/1149}⌉₊ : ℝ)`、`S2of_eq_paper_S2` 同形（`⌈N^{50/309}⌉₊`），见 `Interface.lean`。
- `main.tex:277` 的 `𝒜`：**已确认口径——`aSet` 只取素数**（`D_{1,2}(N)` 的定义数的是 `p` 素数、`N−p` 为 P₂）；若照字面取所有 `p ≤ N`，`𝒜` 只是多了 `N−1` 个元素（`p=0,1` 与合数），对主定理的影响是 `o(N/log²N)`，可忽略。
- 以前那三个可选处置（(1) 补 ω(N) 差引理、(2) 改语义、(3) 分层 `S_paper`）已作废，留作历史记录。
### 8.4 候选模块闭包实测 & 缺口定位（2026-12-12）

闭包定义：从模块出发沿 `^import` BFS 到的 Mathlib 模块数（`X/Y` = 闭包含 Mathlib / 不含 Mathlib；平台规则：全站上限 32（`CONTRIBUTING.md:53`），英文上限 16（`:55`））。

| 候选模块 | 闭包（含/不含 Mathlib） | 判定 |
|---|---|---|
| `SynthWu2008` | **114 / 113** | 唯一同形状成品（Chen 0.418 级双筛），**超限 3.5 倍**，不可导入 |
| `SieveDirect` | 43 / 42 | 下界筛、条件式，超限 |
| `LinearSieveBridge` | 34 / 33 | `siftSum_one_lower` 条件于 `BilinearRemProp`，超限 |
| `LinearSieveDensity` | 33 / 32 | 超限 |
| `LichtmanPascadi`（密度本体） | 1 / 0 | 只有 GL(n) Rankin–Selberg 密度不等式，**没有到分布水平的 pipeline** |
| `UnconditionalShort`（BV + Siegel–Walfisz） | 1 / 0 | 可用；`BombieriVinogradov` 的 level 是 **1/2** |
| Mathlib `SelbergSieve` / `SelbergSharpLargeSieve` / `AnalyticLargeSieve` | 1 / 0 | 只有**上界**筛；见 `S3Selberg.lean` 头的接口说明 |

**缺口定位（一句话）**：从 `1/2` 抬到 `1.9728` 缺的恰好是 **`l21`（`main.tex:167`：Lichtman 2025 定理 2 的推论 `ϑ_{1/500}(N) ≥ 19101/32000 > 1/2`，及 `ϑ₁(t₁,t₂,t₃)`/`ϑ₁(t,1/500,1/500)` 的二元/三元形式）**；连带 `l22`（`main.tex:193`）、`l23`（`main.tex:220`）、`l24`（`main.tex:246`）。不是缺 BV（仓库已证 `bombieriVinogradov_of_siegelWalfisz`）、不是缺线性筛骨架（`siftSum_one_lower` 在，条件于 `BilinearRemProp`）、也不是缺 Selberg 筛（Mathlib 有上界版）。`l21` 不能从 BV「加强」出来：BV 是大筛+特征和，Lichtman 是 GL(n) 密度+数论变换，两条 pipeline 不同族。
（iii）**保真性缺口（2026-12-12；我们的 `Qset`/`Rset` 未带 `(p₁p₂,N)=1`，父提出的「自动满足」论证经复核不成立）**：`aSet N` 的元素是 `N−p`（素数减出来的差），**不是素数**；若 `q ∣ N` 且 `q` 在窗口内，元素 `a = N−q = q·(N/q−1)` 可能存活——具体 `N = 360000`、`q = 3`（`3 ∣ N`）、窗口 `[N^{1/500}, N^{100/1149}) = [2,4)`（`q=3` 在内）、`a = N−3 = 359997 = 3·11·10909`、`zLo = N^{1/500} ≈ 1.026` 使 `P(zLo) = 1`，且 `11` 与 `N` 互素，故 `S(𝒜_q; zLo)` 与两层次筛都非零。因此「`q ∣ a` 且 `q` 素数 ⇒ `q = p`」只在 `a` 本身是素数时成立，实际不成立。两种读法：(a) 若论文 `S(𝒜;𝒫(N),z)` 的筛集是 `𝒫(N) = {p : (p,N)=1}`（`main.tex:282`），则我们的 `primorialOddR`（所有奇素数 `<z`，`SieveReal.lean`）就已偏离，展开式应对 `Qset`/`Rset` 加 `Nat.Coprime q N` 过滤后重证；(b) 若 `P(z)` 按 `main.tex:286` 对所有奇素数，则论文的 `(p₁p₂,N)=1` 限制只丢掉总量 `O(N^{1/11.49})` 的项，被 `l31` 的 `O(N^{10.49/11.49})`（`main.tex:308`）吸收——论文的和式仅在误差意义下等于展开式。`S3Expansion.lean`/`S1S2Expansion.lean` 证的是**无限制 `Qset`/`Rset` 下的精确恒等式**，不声称等于论文的限制和；此条待裁决（父需在 (a)/(b) 之间定口径）。

### §8 补记（2026-12-12，第 66–67 步）：`SegSide` v1 规格已废弃（不可满足），改为 `SieveErrBound`

机械层的最后一段（`SegUpper.SegSide` ⇒ `Reduction.B3Segments` 的 `lo`/`hi`）此前用两对
人工上下限表述：`loCoef`（`δ ≤ 1`）与 `loNum`（`z²(1+log z)⁴ ≤ δ`），`hi` 同构。
**这两条互不相容**：按 `err_d = δ/d`，`hErrSum` 给 `δ ≤ z²(1+log z)⁴/M(z)`（`M(z) = Σ_d 4^{ω(d)}/d
≈ (log z)⁴`），`hnumeric` 给 `δ ≥ z²(1+log z)⁴ + 1/S`，`z ≥ 2` 即无解 ⇒ `SegSide` v1 内容为空。

v2（`LinkPremises.lean` 文件末）改成**一条**不等式：

```
SieveErrBound N p z ε : 1/sieveProd N z + Σ_{d | primorialCopN N z} |λ²_d|·|rem d| ≤ errTerm N ε p
```

`LinkPremises_of_sieveErr`（真推）、`lo_of_sieveErr`、`SegUpper.lo_of_side` / `B3Segments_of_side`
已全部走这条；`SegSide` 只剩 `loErr` / `hiErr` / `mid` / `numeric` 四个字段。

**但第 67 步的非空性体检发现 v2 在 `ν q = 1/q` 下也不成立**（`lab/b3-numeric-premises.md` §9）：
`aSet N` 的元素是 `N − q`，对奇素数 `d` 有 `d | a ⟺ q ≡ N (mod d)` ⇒ 真实比例是 `1/(d−1)`
而不是 `1/d`，于是 `rem_d = #A/(d(d−1))`，`Σ_d |λ²_d|·|rem_d| = Θ(#A)`，而预算
`errTerm = Θ(#A / log N)`。数值：`N = 10^6`（`z = 4`、`p = 7`）误差和 `2175.67` vs 预算 `5.98`（363 倍）；
换成 `ν q = 1/(q−1)` 同一算式降到 `1.5`（真实 AP 涨落），预算有 4 倍余量。

⇒ **局部密度是建模决策，待裁决**（改 `ν` 会同时改 `sieveProd`/`segMain`，而它们是 `B3Interface`
的定义、`S3bound` 的对照物）。三个方案见 `lab/b3-numeric-premises.md` §9.3。
