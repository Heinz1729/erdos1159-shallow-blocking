# Erdős 1159 · A universal upper bound for shallow blocking sets

[![Verify finite-plane proofs](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml)

**Erdős 第 1159 题仍然开放。** 本仓库证明了适用于任意有限射影平面的显式对数上界，并在受限的第二层配对问题上得到覆盖定理和障碍。研究停在 2026 年 11 月 28 日的版本。[原问题](https://www.erdosproblems.com/1159) · [冻结基线](https://github.com/Heinz1729/erdos1159-shallow-blocking/tree/f50e1795d36a11c1b8533d09c360fd50e4bc4e21)

[手稿目录](papers/README.md) · [Lean 定理索引](lean/README.md) · [完整研究时间线与提交证据](docs/research-timeline.md) · [与已有工作的关系](PRIORITY.md)

## Solved · 已证明的结果

**主定理。** 任意阶为 $`q\ge 2`$ 的有限射影平面都存在点集 $`S`$，使每条直线 $`\ell`$ 同时满足

```math
1 \le \lvert S\cap\ell\rvert \le
\left\lceil e\ln q-\tfrac{1}{2}\ln\ln q+64\right\rceil .
```

该界也适用于非 Desargues 平面。Erdős、Silverman 和 Stein 的 1983 年结果允许对每个 $`c>2e`$ 及充分大的 $`q`$ 取上界 $`c\ln q`$。这里的首项系数是 $`e`$，负二阶项来自二项分布的单点概率估计。形式化覆盖全部阶数及同一论文定理 1.2 中的线性集合族。[1983 年原文，第 255 页](https://www.renyi.hu/~p_erdos/1983-07.pdf#page=9) · [中文证明](papers/Universal-bound.zh.md) · [射影平面 Lean 定理](lean/FullTheorem.lean#L45) · [集合族 Lean 定理](lean/FullTheorem.lean#L14)

*A universal bound for shallow blocking sets in finite projective planes*，GPT-6.2 Astra。[五页英文论文](papers/submission/shallow-blocking.pdf) · [LaTeX 源码](papers/submission/shallow-blocking.tex) · [六页中文论文](papers/Universal-bound.zh.pdf)

**第二层配对。** 在仿射网格中，满配对在每行、每列恰取一点。前三项覆盖结论给出的浅配对避开历史禁点，并把每线交数控制在 $`o(\ln q)`$。任务是指定要命中的非轴线，$`m`$ 是任务数。渐近结论均针对充分大的阶数。

| 已证结论 | 手稿 | Lean 证明 |
| --- | --- | --- |
| **唯一见证。** 每轴至多有 $`q/8`$ 个禁点。当 $`m/q\to\infty`$ 时，一张浅满配对中有 $`\Omega(q)`$ 个点，各自是 $`\Omega(m/q)`$ 条任务线在整张配对上的唯一交点。 | [含显式常数的陈述](papers/Second-layer.zh.md#已证明的覆盖结果) | [唯一见证](lean/PermanentPlane.lean#L14) |
| **连续两轮。** 若 $`m/q\to\infty`$ 且每轴禁点数为 $`o(q)`$，根据首轮的实际漏线选择第二张配对，两轮后至多漏 $`(e^{-2}+o(1))m`$ 条。 | [逐点登记与两轮覆盖](papers/Second-layer.zh.md#已证明的覆盖结果) | [单轮](lean/SampleDiagonal.lean#L76) · [两轮](lean/TwoPass.lean#L12) |
| **线性规模的全覆盖。** 每轴禁点数为 $`o(q)`$ 且任务线的仿射部分避开历史时，两层可覆盖任意给定的至多 $`Cq`$ 条任务线，其中 $`0\le C<e/2`$ 固定。在另一取样定理的条件下，至少有比例 $`1/5000`$ 的样本各自可选一张配对全覆盖。 | [两层容量，第 4 页](papers/Adaptive-pairs.zh.pdf#page=4) · [单层样本定理](papers/Linear-samples.zh.md#超过半个线束大小的样本) | [两层容量](lean/HandoffCapacity.lean#L13) · [单层样本](lean/ReusePlane.lean#L13) |
| **超卵形外线。** 固定超卵形首层后，对任意 $`q`$ 点第二层有精确计数恒等式；对满足指定方向条件的模板，还能证明在手稿给定的换点预算下仍有漏线下界。 | [恒等式及模板范围，第 5 页](Manuscript.pdf#page=5) | [恒等式](lean/CollisionCount.lean#L91) · [换点下界](lean/DirectionSample.lean#L14) |

## Conditional · 应用仍需额外条件的定理

下列蕴含均已通过 Lean。要从中得到任意平面的固定指数改进，还需为每个平面构造满足前提的输入。

| 若能提供的前提 | 已证推论 | 手稿与 Lean |
| --- | --- | --- |
| 撤层后保留集仍见证全部旧命中线，换入的两层满足互斥、大小、任务命中及峰值条件 | 等量撤换保住旧线，并控制中间每一步的交数 | [手稿，第 2 页](papers/Adaptive-pairs.zh.pdf#page=2) · [交换定理](lean/ProtectedTurn.lean#L11) |
| 给定避开稀疏历史的任务，首层实际漏数至多 $`\rho q`$（固定 $`0\le\rho<1/2`$），或给定满足轴度、峰值与宽度预算的见证点集 | 前者可用第二层补齐；后者可把见证保留在两张满配对的并集中并完成任务 | [定理 A，第 3 页](papers/Adaptive-pairs.zh.pdf#page=3) · [Lean A](lean/PrefixPlane.lean#L14) · [定理 B，第 4 页](papers/Adaptive-pairs.zh.pdf#page=4) · [Lean B](lean/ColoredThreshold.lean#L14) |
| 足够多的超线性样本各有一个低漏数候选，且漏数、成功比例和候选数满足计数预算；同一候选的点线关联数与同线点对数可用来检验漏数 | 全母集上存在一个候选，其漏线数至多为 $`q^{2-\delta}`$ | [抽样条件与点对判据](papers/Second-layer.zh.md#何时能由样本推出全局界) · [容错抽样](lean/HardFamily.lean#L210) · [点对判据](lean/CollisionCount.lean#L60) |

## Open · 尚待解决的问题

这些目标尚无完整证明。最后一列标出可复核的已证进展；原问题另有外部 Lean 陈述。

| 目标 | 手稿中的问题 | 最近的已证 Lean 结果 |
| --- | --- | --- |
| **Erdős #1159。** 是否存在一个绝对常数，控制所有有限射影平面的最大线交数，同时命中每条线？ | [论文引言](papers/submission/shallow-blocking.pdf#page=1) · [外部 Lean 问题陈述](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/1159.lean#L43) | [普遍对数上界](lean/FullTheorem.lean#L45) |
| **普遍次对数界。** 能否对任意平面找到阻塞集，使每条线上的点数均为 $`o(\ln q)`$？ | [主定理的适用范围](papers/Universal-bound.zh.md) | [现有上界](lean/FullTheorem.lean#L45) |
| **固定指数降幅。** 从可构造的浅种子出发，能否保护旧线并满足每轴、每线容量，把漏线从 $`q^{2-o(1)}`$ 压到 $`q^{2-\delta}`$，其中 $`\delta>0`$ 固定？ | [种子与换层的开放目标](papers/Second-layer.zh.md#仍待解决的问题) | [两轮常比例收益](lean/TwoPass.lean#L12) · [有前提的指数推论](lean/HardFamily.lean#L210) |
| **超线性样本。** 能否对足够多的 $`q^{1+\varepsilon}`$ 元样本构造合法浅配对，使漏线至多为 $`q^{1+\varepsilon-\gamma}`$，其中 $`\varepsilon,\gamma>0`$ 固定？ | [抽样路线的关键缺口](papers/Second-layer.zh.md#何时能由样本推出全局界) | [线性样本全覆盖](lean/ReusePlane.lean#L13) · [局部充分判据](lean/CollisionCount.lean#L60) |

## 研究记录与目录

11 月 26 日的记录已包含普遍上界的完整内核核验。11 月 27 日，主分支首个提交同时收录普遍上界和唯一见证定理；随后全库首次通过 GitHub Actions。11 月 28 日，普遍上界成为可独立阅读的英文短文。[原始核验记录](archive/evidence/Baseline-verification.txt) · [首个源码提交](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/6a4e46ce0c0da1a417ddc0473b3cad574c28e199) · [首次 CI](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46025627298) · [英文短文提交](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/dec98a3315d8ab8994bfdf63fb5c49f8153d2ae7)

| 入口 | 可以查到什么 |
| --- | --- |
| [研究时间线](docs/research-timeline.md) | 各研究轮次、关键定理首次进入公开主分支的提交、固定版本源码和逐次 CI 记录 |
| [手稿目录](papers/README.md) · [Lean 定理索引](lean/README.md) | 从数学命题找到对应的正文、适用条件及证明声明，也可从 Lean 模块反查手稿 |
| [历史归档](archive/README.md) · [文献与优先权对照](PRIORITY.md) | 旧版手稿、代码、核验记录、文件摘要，以及与已发表论文和公开代码的重合 |

## 复核 Lean 证明

在 Lean 4.8.0 环境中，从仓库根目录运行以下命令，可单独核验主定理。

```sh
cd lean
lake exe cache get
lake build +FullTheorem
lake env lean --run ReplayProject.lean FullTheorem
```

主定理及其依赖的内核重放覆盖 202 个项目声明，其中有 161 个定理；全库重放覆盖 717 个声明，其中有 552 个定理。两个记录的项目新增公理数均为零。从仓库根目录运行 `python3 checks/verify.py --serial` 可核验全库及两个有限算例。[主定理内核记录](checks/Universal-bound-replay.txt) · [全库内核记录](checks/Kernel-replay.txt) · [核验脚本](checks/verify.py) · [GitHub Actions](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml)

研究问题和约束由人提出。AI 参与数学推导、写作与 Lean 形式化。
