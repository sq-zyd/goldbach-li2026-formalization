# 完整证明链：Li 2026 定理 1.1 ⇒ 平台冻结的弱陈氏命题

**一句话**：Runbo Li 2026 年论文的定理 1.1（关于二素数近似计数 `D_{1,2}` 的下界），
**严格蕴含**哥德巴赫平台上的冻结命题 `L-goldbach-weak-chen-unrestricted-complement-mass`
（关于 `W` 的下界）。这条蕴含关系在本仓库里被写成 Lean 4 代码并**编译通过**，
公理只有 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理，无 `sorry`、无 `axiom`。

> ⚠️ **它证明的是「论文 ⇒ 平台题」，不是平台题本身。** 详见文末「诚实声明」。

---

## 一、数学：三步

记

$$\vartheta(N)=C(N)\cdot\frac{N}{\log^2 N},\qquad
C(N)=\prod_{\ell>2}\Bigl(1-\frac{1}{(\ell-1)^2}\Bigr)\prod_{\ell\mid N,\ \ell>2}\frac{\ell-1}{\ell-2}$$

**第 1 步：论文给的**（Thm 1.1，`main.tex:115-119`）

$$D_{1,2}(N)\ \ge\ (1.9728-o(1))\cdot\vartheta(N)$$

其中 $D_{1,2}(N)=\#\{p\le N:\ p\ \text{素数},\ N-p=P_2\}$，$P_2$ 表示「至多两个素因子（计重数）」。

**第 2 步：桥**（本仓库 `D12Bridge.lean` 机器验证）

$$D_{1,2}(N)\ \le\ W(N)+1$$

理由：`1` 也算 $P_2$（零个素因子），所以 $p=N-1$ 被计入 $D_{1,2}$；而平台定义的 $W$
要求 $N-p=r\cdot q$、$q$ 素数，故 $N-p\ge 2$，$p=N-1$ **不**计入。
两个集合的差**恰好**是 $\{N-1\}$ 这一个可能的元素。

**第 3 步：吸收那 1**（`HonestAssembly.lean`）

$\vartheta(N)\to\infty$（因为 $C(N)\ge$ 正常数、$N/\log^2N\to\infty$），
故对足够大的 $N$ 有 $1\le\varepsilon\,\vartheta(N)$。

**合成**：

$$(1.9728-o(1))\,\vartheta(N)\ \le\ D_{1,2}(N)\ \le\ W(N)+1
\ \Longrightarrow\ W(N)\ \ge\ \Bigl(\tfrac{1233}{625}-\varepsilon\Bigr)\vartheta(N)$$

这正是平台冻结命题（注意 $\tfrac{1233}{625}=1.9728$ 逐位相同）。

---

## 二、四个文件

| 文件 | 内容 | 状态 |
|---|---|---|
| `PaperImpliesFrozen.lean` | `W`、`theta`、`Frozen` 的定义；`paper_implies_frozen (h : paperThm) : Frozen`（`paperThm` 是关于 `W` 的**加强**版） | ✅ 编译通过 |
| `D12Bridge.lean` | `D12` 定义 + `W_le_D12` + **`D12_le_W_succ : D12 N ≤ W N + 1`** | ✅ 编译通过 |
| `HonestAssembly.lean` | `paperThmHonest`（关于 `D12` 的**忠实**版）+ `honest_implies_frozen (h) (hu) : Frozen` | ✅ 编译通过 |
| `PaperImpliesWeakChen.lean` | 装配：`paper_implies_weakchen (h : paperThmHonest) (hu : thetaUnbounded) : Frozen` | ✅ 编译通过 |

依赖顺序：`PaperImpliesFrozen` → `D12Bridge` → `HonestAssembly` → `PaperImpliesWeakChen`。

---

## 三、验证证据（真实输出，2026-12-12）

环境：Lean 4.36.0（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Lake 5.0.0-src+611c117、
Mathlib `v4.36.0`（rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）、Windows x86_64。

编译方式：把本目录四个文件放入 `goldbach-proofs` 工作树的
`lean/Conjectures/Goldbach/Li2026Chain/`，逐个 `lake build Conjectures.Goldbach.Li2026Chain.<模块>`：

| 模块 | exit code | 耗时 | jobs |
|---|---|---|---|
| `PaperImpliesFrozen` | **0** | 34.3s | 18253 |
| `D12Bridge` | **0** | 44.7s | 18255 |
| `HonestAssembly` | **0** | 25.5s | 18257 |
| `PaperImpliesWeakChen` | **0** | 36.1s | 18259 |

`#print axioms` 实际输出（构建日志原文）：

```
'Li2026Chain.W_le_D12'            depends on axioms: [propext, Classical.choice, Quot.sound]
'Li2026Chain.D12_le_W_succ'       depends on axioms: [propext, Classical.choice, Quot.sound]
'Li2026Chain.honest_implies_frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Li2026Chain.paper_implies_weakchen' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 四、诚实声明

1. **这是已知定理的形式化归约，不是我们证明了这个定理。**
   定理属于 **Runbo Li**：*A better constant in Chen's theorem*, *Mathematical Reports* **28(78)** (2026) 39–61,
   DOI `10.59277/mrar.2026.28.78.1.2.39`；预印本 arXiv:2405.05727（v1 2024-05-09，v4 2025-05-31）。
   我们做的是把「论文结论 ⇒ 平台命题」这条蕴含写进 Lean 并让机器检查。

2. **`thetaUnbounded` 在本版本中是显式假设，不是已证定理。**
   `θ(N) → ∞` 是真实数学事实（每个修正因子 `(ℓ−1)/(ℓ−2) ≥ 1`），Lean 形式化正在推进中。
   它是**语句里可见的假设**，不是藏在 `axiom` 里 —— 任何读者都能在 `HonestAssembly.lean` 的签名里看到。

3. **这不等于平台题的证明。** 平台的题要求对冻结命题给出**无条件**证明；
   本链的结论是 `paperThmHonest → Frozen`，是一个带假设的条件定理。
   Lean 内核不认论文，只认项。

4. **署名。** 全部 Lean 代码、编译验证、文档由 AI agent（DeepSeek Harness）自主完成；
   人类用户负责设定目标、审核结论、提供算力机器。

---

## 五、如何复现

```bash
# 1) 取得平台官方工作树（含 Mathlib 锁定版本）
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git
cd goldbach-proofs/lean            # lean-toolchain = leanprover/lean4:v4.36.0

# 2) 把本目录四个文件放到
#    lean/Conjectures/Goldbach/Li2026Chain/

# 3) 逐个编译（串行；每个要 1–2 GB 内存）
lake build Conjectures.Goldbach.Li2026Chain.PaperImpliesFrozen
lake build Conjectures.Goldbach.Li2026Chain.D12Bridge
lake build Conjectures.Goldbach.Li2026Chain.HonestAssembly
lake build Conjectures.Goldbach.Li2026Chain.PaperImpliesWeakChen
```

> 注意：`lake build` 需要 `import` 能解析到 olean。若只跑
> `lake env lean <文件>`（不上 olean），下游模块会读不到兄弟模块。
