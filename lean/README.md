# Lean 证明索引

下列链接直达定理声明和证明。主定理使用 mathlib 的有限射影平面公理。第二层研究中的“任务”指要求命中的指定非轴线，“浅”指每条线上的点数有统一的次对数上界。[手稿目录](../papers/README.md) · [研究时间线](../docs/research-timeline.md)

## Solved · 已证结论

| 结论及适用范围 | Lean 声明 | 手稿 |
| --- | --- | --- |
| 任意有限射影平面的阻塞集上界，首项系数为 e，含负的二阶项 | [projectivePlane_logarithmic_blocking](FullTheorem.lean#L45) · [集合族推广](FullTheorem.lean#L14) | [主定理与完整证明](../papers/Universal-bound.zh.md) |
| 一张历史全新的浅满配对中，有许多点各自是多条指定线的唯一见证 | [physical_private_centers](PermanentPlane.lean#L14) | [唯一见证定理](../papers/Second-layer.zh.md#已证明的覆盖结果) |
| 对超线性任务族，在每轴历史禁度为次线性时，按实际余集连续选两张配对，漏线比例至多为 e⁻² 加趋零误差 | [单轮登记](SampleDiagonal.lean#L76) · [two_pass](TwoPass.lean#L12) | [连续两轮的证明，第 4 页](../Manuscript.pdf#page=4) |
| 母集至少有 12q 条任务线、任务避开历史、每轴禁度至多 q/8 时，给定大小的样本中，至少比例 1/5000 的样本各可选一张配对全覆盖 | [plane_linear_sample_reuse](ReusePlane.lean#L13) | [定理二与计数证明](../papers/Linear-samples.zh.md#超过半个线束大小的样本) |
| 每轴禁度为次线性且任务线避开历史时，任意指定的至多 Cq 条任务线均可由两张浅满配对覆盖，其中 0 ≤ C < e/2 固定 | [两层全覆盖](HandoffCapacity.lean#L13) | [两层容量，第 4 页](../papers/Adaptive-pairs.zh.pdf#page=4) |
| 固定超卵形首层，对任意含 q 点的第二层，外线上的重复命中与漏线数满足精确恒等式 | [hyperoval_identity](CollisionCount.lean#L91) | [恒等式，第 5 页](../Manuscript.pdf#page=5) |
| 对所有满足指定方向限制的超卵形外线模板，在定理的峰值与换点预算内仍有漏线下界 | [换点界](DirectionSample.lean#L14) · [样本频率界](DirectionTransfer.lean#L13) | [模板条件及障碍](../papers/Second-layer.zh.md#对特定第二层的障碍) |

## Conditional · 已证的条件推论

| 需要提供的条件与所得结论 | Lean 声明 | 手稿 |
| --- | --- | --- |
| 足够多的超线性样本各有合法候选，且样本漏数、成功比例和候选总数满足对数预算，可推出全局固定指数降幅。关联数与同线点对数给出单样本的充分判据 | [robust_log](HardFamily.lean#L162) · [fixed_saving](HardFamily.lean#L210) · [transfer](CollisionCount.lean#L60) | [样本到全局](../papers/Second-layer.zh.md#何时能由样本推出全局界) |
| 任务避开历史且每轴禁度为次线性时，先固定浅首层。此后指定的任务若实际至多漏 ρq 条（固定 ρ < 1/2），第二层可补齐；给定每轴至多两点的干净浅见证核并留有线性余量时，两层可同时保核、完成任务 | [固定首层后的补全](PrefixPlane.lean#L14) · [保留见证核的补全](ColoredThreshold.lean#L14) | [定理 A、B 及前提，第 1 页](../papers/Adaptive-pairs.zh.pdf#page=1) |
| 保留层已接手全部旧线，且两张新层满足命中、互斥与负载条件，可等量换入并保护旧线 | [exchange](ProtectedTurn.lean#L11) | [交换的适用条件，第 2 页](../papers/Adaptive-pairs.zh.pdf#page=2) |

## Open · 尚待解决的问题

- **Open · 超线性样本与固定指数。** 足够多的超线性样本能否满足容错预算？从可构造种子出发，能否在任意平面保住旧线、维持次对数峰值，并将空线数从 $q^{2-o(1)}$ 压到 $q^{2-\delta}$，其中 δ 为固定正数？仓库分别给出了条件转移和两轮常比例界。[开放目标](../papers/Second-layer.zh.md#仍待解决的问题) · [条件转移](HardFamily.lean#L210) · [两轮界](TwoPass.lean#L12)
- **Open · 次对数与绝对常数。** 对任意有限射影平面，能否在命中每条线的同时得到普遍次对数上界，或者 Erdős 所问的绝对常数上界？本仓库可核验的是对数上界。[论文中的问题陈述](../papers/Universal-bound.zh.md) · [已证上界](FullTheorem.lean#L45) · [绝对常数的外部 Lean 陈述（开放）](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/1159.lean#L43)

## 核验

在本目录使用 [Lean 4.8.0](lean-toolchain) 运行下列命令，可单独构建和重放普遍上界。

```sh
lake exe cache get
lake build +FullTheorem
lake env lean --run ReplayProject.lean FullTheorem
```

主定理及依赖的重放记录包含 202 个项目声明，其中有 161 个定理，项目新增公理为零。从仓库根目录运行 `python3 checks/verify.py --serial` 可复核全库及两个有限算例。[主定理重放记录](../checks/Universal-bound-replay.txt) · [全库核验脚本](../checks/verify.py) · [全库重放记录](../checks/Kernel-replay.txt)
