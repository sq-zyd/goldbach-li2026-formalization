# Li 2026 ⇒ 平台冻结命题 · Lean 4 部分形式化

> **状态：2026-12-13 暂停。** 平台上的 S₁、S₂ 与父题 `L-goldbach-weak-chen-unrestricted-complement-mass`
> 均已被其他参与者证明并关闭（`status=proved`，`verified_proof` 已签发）。本仓库不再更新，
> 保留全部过程产物供后来者参考。详见 [docs/status/PROJECT-HANDOFF-20261213.md](docs/status/PROJECT-HANDOFF-20261213.md)。

## 一句话说明这是什么

把 Li 2026 那篇关于弱 Goldbach / Chen 型下界论文的**机械层**完整形式化，并把最后的
筛法输入精确定位到"论文哪一行、需要多强的外部定理"。**结论是条件式**：`7 条具名输入 ⇒ 冻结命题本体`，
我们从未声称无条件，也从未把 l21（自守形式谱理论）当成已证事实。

## 30 秒地图

```
github-repo/
├── formalization/
│   ├── li2026/        79 个 .lean / 18,375 行 —— 主交付（全 sorry-free）
│   ├── Li2026/        9 个早期模块快照（已被 li2026/ 覆盖，留作历史）
│   └── chain/         顶层归约链快照（PaperImpliesFrozen / D12Bridge）
├── numerics/          Python 复现脚本（只依赖 numpy，带 --check 自断言）
├── docs/
│   ├── status/        项目现状、S1/S2 状态、S1 数值预算
│   ├── analysis/      技术分析（l21 可行性、S3 数值、编码对照…）
│   └── history/       已过时但留存的记录（旧 README、更正声明、外部来信）
└── README.md          本文件
```

## 我想了解 X，该读哪个文件

| 想知道的 | 读这个 |
|---|---|
| 项目做完了什么、为什么停 | [docs/status/PROJECT-HANDOFF-20261213.md](docs/status/PROJECT-HANDOFF-20261213.md) |
| S₁ 到底证到哪一步 | [docs/status/S1-STATUS-20261213.md](docs/status/S1-STATUS-20261213.md) |
| S₂ 到底证到哪一步 | [docs/status/S2-STATUS-20261213.md](docs/status/S2-STATUS-20261213.md) |
| 为什么离不开 l21（自守形式谱理论） | [docs/analysis/l21-reproduction-feasibility.md](docs/analysis/l21-reproduction-feasibility.md) |
| 外面的世界有没有现成实现 | [docs/analysis/l21-external-landscape.md](docs/analysis/l21-external-landscape.md) |
| 论文 (13)(14)(15) 是怎么变成 Lean 的 | [docs/analysis/MAINCHAIN.md](docs/analysis/MAINCHAIN.md) |
| 41 个文件的对应关系 | [docs/analysis/weakchen-encoding-map.md](docs/analysis/weakchen-encoding-map.md) |
| 数值怎么复现 | [numerics/README.md](numerics/README.md) |
| Lean 文件按功能怎么分组 | [formalization/li2026/README.md](formalization/li2026/README.md) |
| 全部文档索引 | [docs/README.md](docs/README.md) |

## 硬数字

- `formalization/li2026/`：**79 个 `.lean`、18,375 行、939,907 字节**，`sorry`/`admit`/`axiom`/`native_decide` **零命中**，
  `#print axioms` 抽查全部只有 `[propext, Classical.choice, Quot.sound]`。
- 已证：论文 (13)(14)(15) 的**精确展开**（等式，非不等式）、`S1of = S1expC`、`S2of = S2expC`、
  S₁ 常数 `12.902021` 与 S₂ 常数 `6.533916` 的数值件（S₂ 那条是真证，不是数值假设）、
  顶层归约 `paperThmHonest ⇒ frozen`（含奇偶性修正）。
- 未证（= 具名输入）：`L21SignedInputFamily`（l21：水平 `19101/32000` 的 AP 素数分布）、
  以及依赖它的 `S1PaperSieveLower` / `S2PaperSieveLower`。

## 复现

```bash
# 数值（4–5 秒，输出自带断言）
python numerics/s1_paper_expr.py --check    # 12.902161032
python numerics/s2_paper_expr.py --check    # 6.533930180

# Lean（单文件，勿用 lake build，内存要 2 GB 以上）
cd goldbach-work/lean
lake env lean -o .lake/build/lib/lean/Conjectures/Goldbach/Li2026/X.olean \
              -i .lake/build/lib/lean/Conjectures/Goldbach/Li2026/X.ilean \
              Conjectures/Goldbach/Li2026/X.lean
```

## 一句话给后来的参与者

这类比赛真正比的不是"能不能证"，而是**"能不能在平台允许的输入里找到最短拼装路径"**。
我们选了论文路线（条件于 l21），别人选了平台自带的 GRH 闭包（水平 0.565）并绕开 S₂/S₃。

## 五条教训（血泪版）

1. **先问"这道题奖励什么"。** 平台明确允许 `import ResearchSupport.GRH`，那不是作弊，是规则承认的捷径。
   开工 2 小时内就该写清"允许的输入 + 赢家最短路径 + 行数估计"。
2. **拼图比赛里"读别人的 API"是核心工作。** 我们给每个候选模块做了接口卡（水平 / 权类 / 余类 /
   误差尺度 / 接入行数），但读得晚、动手更晚。
3. **先并行再收敛。** 出现替代输入就立刻开第二线程；每 4 小时比较两条线的预计完成时间。
4. **验证不换分。** 独立重算只在两种时候做：它挡住我们自己的证明，或有明确外部需求。
5. **机器的硬限制要提前量。** 本机空闲内存约 1 GB，编不动 799 个文件的 GRH 基线，
   导致最后只能"盲写"（用 stub 占位 + 事后静态核对），这条路风险极高。

完整时间线与更多细节见 [docs/history/README-log-until-20261213.md](docs/history/README-log-until-20261213.md)
与 [docs/status/PROJECT-HANDOFF-20261213.md](docs/status/PROJECT-HANDOFF-20261213.md) §3。
