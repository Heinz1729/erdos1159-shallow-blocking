# 手稿与 Lean 证明索引

主论文只讨论任意有限射影平面的普遍上界。可从[五页英文论文](submission/shallow-blocking.pdf)、[中文在线证明](Universal-bound.zh.md)或[六页中文 PDF](Universal-bound.zh.pdf)开始阅读。[英文 LaTeX 源码](submission/shallow-blocking.tex) · [编译说明](submission/README.md) · [主定理内核重放记录](../checks/Universal-bound-replay.txt)

## Solved · 已证明的结论

| 结果与适用范围 | 手稿 | Lean 证明 |
| --- | --- | --- |
| **任意有限射影平面的阻塞集。** 任意阶为 $`q\ge2`$ 的有限射影平面都有点集命中每条线，最大线交数至多 $`\lceil e\ln q-\tfrac{1}{2}\ln\ln q+64\rceil`$。同一界适用于定理 1.2 指定大小、度数和区组数的线性集合族。 | [主论文定理 1.1、1.2](submission/shallow-blocking.pdf) · [中文证明](Universal-bound.zh.md) | [射影平面](../lean/FullTheorem.lean#L45) · [集合族](../lean/FullTheorem.lean#L14) |
| **整张配对上的唯一见证。** 对充分大的 $`q`$，给定 $`m\ge q`$ 条非轴任务线、每行每列至多 $`q/8`$ 个禁点，存在一张避开历史的浅满配对。当 $`m/q\to\infty`$ 时，其中 $`\Omega(q)`$ 个点各自是 $`\Omega(m/q)`$ 条任务线在整张配对上的唯一交点。任务线可经过禁点。 | [第二层手稿第 7–8 页](../Manuscript.pdf#page=7) · [显式常数](Second-layer.zh.md#已证明的覆盖结果) | [整张配对上的唯一见证](../lean/PermanentPlane.lean#L14) |
| **逐点登记与自适应两轮。** 当 $`m/q\to\infty`$、每轴禁点数为 $`o(q)`$，一张浅满配对可给 $`q-o(q)`$ 个点各自登记至少 $`(e^{-1}-o(1))m/q`$ 条互不重复的任务。根据首轮实际漏线再配一轮，总漏线数至多 $`(e^{-2}+o(1))m`$。 | [在线陈述](Second-layer.zh.md#已证明的覆盖结果) · [逐点登记完整推导，HTML](Registration-details.zh.html) | [单轮](../lean/SampleDiagonal.lean#L76) · [两轮](../lean/TwoPass.lean#L12) |
| **单层对线性样本的全覆盖。** 对至少 $`12q`$ 条仿射部分避开历史的任务线，每轴禁点至多 $`q/8`$。均匀抽取 $`\lfloor q/2\rfloor+\lfloor q/100000\rfloor`$ 条线，至少 $`1/5000`$ 的样本能由一张全新浅满配对全部命中。同文还证明更大任务集的批量登记界。 | [线性样本定理](Linear-samples.zh.md#超过半个线束大小的样本) · [批量登记定理](Linear-samples.zh.md#每个大样本上的多线交接) | [射影平面的样本全覆盖](../lean/ReusePlane.lean#L13) · [批量登记](../lean/ReuseBulk.lean#L11) |
| **两层对指定线性任务的全覆盖。** 每轴禁点数为 $`o(q)`$，任务线的仿射部分避开历史。固定 $`0\le C<e/2`$，任指至多 $`Cq`$ 条这样的线，两张互不相交的全新浅满配对可将其全部命中。 | [自适应配对手稿第 4 页](Adaptive-pairs.zh.pdf#page=4) | [全覆盖](../lean/HandoffCapacity.lean#L13) · [强制与可选任务并存](../lean/HandoffMixed.lean#L12) |
| **超卵形外线恒等式与模板障碍。** 首层为超卵形时，对任意含 $`q`$ 点的第二层有外线计数恒等式。若第二层模板另满足指定方向、割线和外线交数条件，则在给定换点预算下仍有漏线下界。 | [恒等式与换点下界，第 5 页](../Manuscript.pdf#page=5) · [自适应样本障碍，第 6 页](../Manuscript.pdf#page=6) | [恒等式](../lean/CollisionCount.lean#L91) · [换点界](../lean/DirectionSample.lean#L14) · [样本界](../lean/DirectionTransfer.lean#L13) |

## Conditional · 从额外假设推出的结论

下列蕴含已由 Lean 证明。把它们用于任意平面的固定指数改进，还需要构造满足相应前提的见证或配对。

| 已证明的推论 | 应用时需要提供什么 | 手稿与 Lean |
| --- | --- | --- |
| **保护旧线的等量换层。** 撤去旧两层、换入新两层可保持总点数，保留旧命中并控制中途线交数。 | 保留集已见证每条旧命中线；两张新层具有规定大小，满足互斥、峰值与任务覆盖要求。 | [第 2 页](Adaptive-pairs.zh.pdf#page=2) · [交换定理](../lean/ProtectedTurn.lean#L11) |
| **预先选首层，再补实际漏线。** 对稀疏历史和避开历史的任务线族，可先固定一张浅满配对，随后按任务选择第二层。 | 若要对指定样本全覆盖，该样本在这张首层上实际漏掉的线数须至多 $`\rho q`$，其中 $`0\le\rho<1/2`$ 固定。 | [定理 A，第 3 页](Adaptive-pairs.zh.pdf#page=3) · [首层及其补全保证](../lean/PrefixPlane.lean#L14) |
| **保留指定见证芯，再补成两层。** 可把见证全部保留在两层的并集中，并命中指定任务。 | 给出干净见证点集，每轴至多两点且每线峰值为 $`o(\ln q)`$；任务也避开历史，剩余漏线数和见证点数满足定理 B 的线性余量。 | [定理 B，第 4 页](Adaptive-pairs.zh.pdf#page=4) · [见证芯补全](../lean/ColoredThreshold.lean#L14) |
| **容错抽样推出固定指数。** 若足够多的超线性样本各有合法候选，且误差与计数预算满足定理，就有一个候选在整个母集上至多漏 $`q^{2-\delta}`$ 条线。 | 同时控制成功样本比例、每个成功样本的漏线数和候选总数。 | [第 6 页](Adaptive-pairs.zh.pdf#page=6) · [抽样不等式](../lean/HardFamily.lean#L162) · [固定指数推论](../lean/HardFamily.lean#L210) |
| **用点对数检验样本漏线。** 在样本上比较点线关联数和同线点对数，可验证容错抽样所需的局部漏线界。 | 对足够多的样本，同一合法候选须同时达到关联数与点对数条件，并满足全局计数预算。 | [判据，第 4 页](../Manuscript.pdf#page=4) · [局部计数](../lean/CollisionCount.lean#L21) · [全局传递](../lean/CollisionCount.lean#L60) |

## Open · 尚无完整证明的问题

此栏的 Lean 链接指向已证进展。开放目标本身仍没有对应的完整 Lean 证明。

| 开放目标 | 手稿中的问题 | 最近的已证结果 |
| --- | --- | --- |
| **绝对常数。** 是否存在与阶数和平面均无关的常数，使每条线的交数同时在 1 与该常数之间？ | [主论文第 1 页](submission/shallow-blocking.pdf#page=1) · [Erdős #1159](https://www.erdosproblems.com/1159) | [任意平面的普遍对数上界](../lean/FullTheorem.lean#L45) |
| **次对数上界。** 能否对所有平面同时命中全部直线，且最大线交数为 $`o(\ln q)`$？ | [在线手稿的开放问题](Second-layer.zh.md#仍待解决的问题) | [命中所有线的对数上界](../lean/FullTheorem.lean#L45) · [浅配对的两轮部分覆盖](../lean/TwoPass.lean#L12) |
| **固定指数的空线缩减。** 能否从可构造种子出发，保持历史避让、每轴至多两点及次对数峰值，把空线从 $`q^{2-o(1)}`$ 压到 $`q^{2-\delta}`$，其中 $`\delta>0`$ 固定？ | [目标与现有差距](Second-layer.zh.md#仍待解决的问题) | [两轮常比例缩减](../lean/TwoPass.lean#L12) · [固定指数所需条件](../lean/HardFamily.lean#L210) |
| **超线性样本上的幂次节省。** 能否在所需比例的 $`q^{1+\varepsilon}`$ 元样本上构造合法配对，只漏 $`O(q^{1+\varepsilon-\gamma})`$ 条线，其中 $`\gamma>0`$ 固定？ | [样本条件与局部判据](Second-layer.zh.md#何时能由样本推出全局界) | [线性样本的已证基线](../lean/ReusePlane.lean#L13) · [点对数充分条件](../lean/CollisionCount.lean#L60) |

第二层研究的完整手稿另有 [PDF](../Manuscript.pdf) 与 [HTML](../Manuscript.html) 两版。HTML 文件下载后可用浏览器离线阅读。早期关于展开、交换和特殊平面的手稿、代码与核验记录见[历史归档](../archive/README.md)；与其他工作的重合及检索范围见[文献核对记录](../PRIORITY.md)。
