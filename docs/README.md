# 文档索引

按"你可能想问什么"排序。所有路径相对仓库根。

## 1. 现状（先看这里）

| 文件 | 内容 |
|---|---|
| [status/PROJECT-HANDOFF-20261213.md](status/PROJECT-HANDOFF-20261213.md) | 项目交底：做了什么、没做什么、为什么停、怎么续 |
| [status/S1-STATUS-20261213.md](status/S1-STATUS-20261213.md) | S₁（弱 Chen，水平 `N^{100/1149}`）进度 |
| [status/S2-STATUS-20261213.md](status/S2-STATUS-20261213.md) | S₂（水平 `N^{50/309}`）进度 |
| [status/S1-NUMERIC-BUDGET-20261213.md](status/S1-NUMERIC-BUDGET-20261213.md) | S₁ 常数 `12.902021` 的误差预算表 |

## 2. 技术分析

### 2.1 关键外部输入：l21

| 文件 | 内容 |
|---|---|
| [analysis/l21-reproduction-feasibility.md](analysis/l21-reproduction-feasibility.md) | 复现 l21 需要哪些数学机器（Maass 形式、Kuznetsov、DI 谱大筛、Kim–Sarnak），Mathlib 缺什么 |
| [analysis/l21-external-landscape.md](analysis/l21-external-landscape.md) | 生态调研：PrimeGapsLib、Mathlib PR #40921、平台自带谱理论模块的实际落点 |
| [analysis/bottleneck-analysis.md](analysis/bottleneck-analysis.md) | 瓶颈定位：为什么 `19101/32000` 拔不到 1/2 以下 |

### 2.2 主链与归约

| 文件 | 内容 |
|---|---|
| [analysis/MAINCHAIN.md](analysis/MAINCHAIN.md) | 论文 (13)(14)(15) ⇒ `LiInputs` ⇒ `frozen` 的完整链条 |
| [analysis/REDUCTION-20261212.md](analysis/REDUCTION-20261212.md) | 15 个常数 + 4 段的归约说明 |
| [analysis/weakchen-encoding-map.md](analysis/weakchen-encoding-map.md) | 论文符号 ⇒ Lean 名字的逐条对照（最大的一份） |
| [analysis/B3-MECHANICAL.md](analysis/B3-MECHANICAL.md) | B3 段的机械部分拆分 |
| [analysis/M2-TRIAGE-20261212.md](analysis/M2-TRIAGE-20261212.md) | 中段（M2）分诊记录 |

### 2.3 S₁ / S₂ / S₃ 的路线尝试

| 文件 | 内容 |
|---|---|
| [analysis/S1-BJS-20261212.md](analysis/S1-BJS-20261212.md) | 用 BJS 筛函数的尝试与失败原因 |
| [analysis/S1-COARSE-ATTEMPT-20261212.md](analysis/S1-COARSE-ATTEMPT-20261212.md) | 粗包络路线 |
| [analysis/S1-FINAL-ASSESSMENT-20261212.md](analysis/S1-FINAL-ASSESSMENT-20261212.md) | S₁ 终评 |
| [analysis/S2-PI-FEASIBILITY-20261212.md](analysis/S2-PI-FEASIBILITY-20261212.md) | S₂ 用 `π(N;q,a)` 直接做的可行性 |
| [analysis/S2-INDEPENDENT-20261213.md](analysis/S2-INDEPENDENT-20261213.md) | S₂ 常数独立核算（`6.5339` 系列值） |
| [analysis/s3-numeric-check.md](analysis/s3-numeric-check.md) | S₃ 的 `∫min` 数值体检（10.4361–10.4367） |

## 3. 历史记录（已过时，留作证据）

| 文件 | 内容 |
|---|---|
| [history/README-log-until-20261213.md](history/README-log-until-20261213.md) | 原来的根 README：按日期的完整工作流水（最有信息量，但没有任何导航） |
| [history/STATUS-weakchen-20261212.md](history/STATUS-weakchen-20261212.md) | 12 日中午的状态快照 |
| [history/CORRECTION-20261212.md](history/CORRECTION-20261212.md) | 一次自我更正（S₃ 的 `ϑ₁` 假象） |
| [history/external-reply-RuifengCao.md](history/external-reply-RuifengCao.md) | 出题人对 l21 依赖问题的答复 |
| [history/guard-hits.md](history/guard-hits.md) | 平台提交守卫的命中记录 |
| [history/root-snapshot/](history/root-snapshot/) | 三个早期放在根目录的文件（两份 `.lean` + 一份报告） |

## 4. 仓库其它部分

- `formalization/li2026/` —— Lean 主交付，见 [../formalization/li2026/README.md](../formalization/li2026/README.md)
- `formalization/Li2026/` —— 早期 9 模块快照（已被上者覆盖）
- `formalization/chain/` —— 顶层归约链快照，见 [../chain/README.md](../chain/README.md)
- `numerics/` —— Python 复现脚本，见 [../numerics/README.md](../numerics/README.md)
