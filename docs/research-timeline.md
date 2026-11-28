# Erdős 1159 研究时间线

本页追溯从第一份中文证明到公开证明版本 `f50e179` 的演变。主结果是任意有限射影平面的显式对数上界。此后的换点研究得到若干普遍的局部结论、条件性归约和特殊平面上的构造；对任意平面统一节省一个固定幂次仍然开放。[现行结论与状态](../README.md) · [中文主定理](../papers/Universal-bound.zh.md)

## 2026 年 11 月 26 日 · 从普遍上界到连续换点

当天的首份中文稿已经给出首项系数为 $`e`$、二阶项为 $`-\tfrac{1}{2}\ln\ln q`$ 的证明。初稿配套的 `Erdos1159-Lean.zip` 只形式化了部分引理。随后同日的 `Erdos1159-verified.zip` 补全了二项点概率、见证线联合删除、裁剪和修补，最终从 mathlib 的有限射影平面公理直接推出主定理。带日期的核验记录给出 **202 个项目声明、161 个定理、0 个项目新增公理**。此次整理对照了已核验包和公开源码，两者的 `FullTheorem.lean` 字节相同。[11 月 26 日原始核验记录](../archive/evidence/Baseline-verification.txt) · [首次发布的主定理][main-thm] · [六页中文证明](../papers/Universal-bound.zh.pdf)

接下来的研究转向另一问题：在每条线的交数保持次对数时，能否从一个可构造的种子出发，使空线数降到可以收尾的范围？以下按研究包的传承顺序列出。当日沿革的依据是各包的手稿和后一阶段保存的摘要清单。每行提供当时的手稿和一个可单独阅读的原始 Lean 声明，链接文字标明它实际覆盖的步骤。HTML 可下载后在浏览器打开；其原有的相对链接以完整历史工程为基准。单个 Lean 文件依赖原工程的其他模块。每件摘录的原始包名、成员路径和 SHA-256 均列在[来源清单](../archive/milestones/SOURCES.tsv)中。仓库提供两份汇总归档；清单还保留先前 19 个包各自的 SHA-256，其中包括不同版本的研究包与 Lean 包。整理时逐项核对过这 19 份本地原包。[19 个包的摘要清单](../archive/evidence/Previous-archives.txt) · [汇总归档及查验方式](../archive/README.md)

| 阶段 | 当时解决或辨明的事 | 同期手稿或核验材料 |
| --- | --- | --- |
| 次对数探索 · Sublog | 分析旧势函数的下限，以及独立抽样、线性集合族和结构化点集的障碍。由对数界降到次对数的步骤仍缺失。 | [当时的手稿（PDF）](../archive/milestones/sublog/Erdos1159-Sublog-Research.pdf) · [原势证书要求的阈值](../archive/milestones/sublog/PotentialFloor.lean#L41) |
| 联合修补 · Joint | 利用空线之间的相交关系，为安全加点估价。在明确的初始条件下，可连续多次每步命中多条空线；从普通种子持续进入收尾区间仍无一般证明。 | [当时的手稿（HTML）](../archive/milestones/joint/Joint-repair.html) · [单步空线与满线修补](../archive/milestones/joint/JointRepair.lean#L308) |
| 跨线束协调 · Cross | 研究不同线束间的单点线交接、备用点与 Hall 匹配，并区分一般平面的收尾条件与 André 平面的特殊构造。 | [当时的手稿（HTML）](../archive/milestones/cross/Cross-repair.html) · [分步 Hall 交接](../archive/milestones/cross/CrossPencil.lean#L84) |
| 成批撤换 · Turnover | 根据当前空线配置选取配对和交换循环，分别核算批末点数及先装后撤的中间峰值。 | [当时的手稿（HTML）](../archive/milestones/turnover/Turnover.html) · [有限双层交换的充分条件](../archive/milestones/turnover/TwoLayerExchange.lean#L47) |
| 同方向截距 · Intercepts | 把同一方向的截距缺口分派给不同配对，给出必须协同执行两个循环的有限证书。 | [当时的手稿（HTML）](../archive/milestones/intercepts/Manuscript.html) · [17 阶配对循环的保线证书](../archive/milestones/intercepts/PairedRectangles17.lean#L73) |
| 自适应循环 · Adaptive | 依据当前空线决定下一批循环。在固定保护层和行列方向时，可以进行预定的若干轮等量交换；手稿分析了保护层的寿命。 | [当时的手稿（HTML）](../archive/milestones/adaptive/Adaptive-exchanges.html) · [按当轮剩余线选纤维](../archive/milestones/adaptive/ResidualChoice.lean#L12) |
| 双层交换 · Double | 在一个 7 阶种子上，单换一层无法修补任何空线，同时换两层可修三条。实验和证明区分了特定端点约束与一般平面的迭代问题。 | [当时的手稿（PDF）](../archive/milestones/double/Erdos1159-Double.pdf) · [7 阶双层交换证书](../archive/milestones/double/DoubleSeven.lean#L66) |
| 全新点池 · Fresh | 区分两个要求：未用点足以击中许多空线，以及旧层撤去后已命中的线能否交接。给出冻结的例子和特定偶阶平面族的清零结果。 | [当时的手稿（PDF）](../archive/milestones/fresh/Erdos1159-Fresh.pdf) · [特定偶阶族的等量撤换](../archive/milestones/fresh/FreshStrict.lean#L168) |
| 更新见证 · Moving | 手稿给出随轮次更新的见证和真交接；经过至多 $`R=o(\ln q)`$ 批可使余量至多为初值的 $`4^{-R}`$ 倍。每轮一般只能撤去选定的旧点，等量撤两整层的结论仍缺。该一般渐近轨迹含纸面概率论证。 | [当时的手稿（PDF）](../archive/milestones/moving/Erdos1159-Moving.pdf) · [下一批的见证交接](../archive/milestones/moving/MovingHandoff.lean#L109) |

## 2026 年 11 月 27 日 · 指定任务、两层覆盖与唯一见证

| 阶段 | 当时解决或辨明的事 | 同期手稿或可复核入口 |
| --- | --- | --- |
| 撤两层的代价 · Pairs | 刻画撤去候选旧层后需要接手的线。对特定范数扭曲的 André 平面建立连续零交接交换及末轮清零。 | [当时的手稿（PDF）](../archive/milestones/pairs/Erdos1159-Pairs.pdf) · [André 族的末轮交接](../archive/milestones/pairs/AndreTerminal.lean#L12) |
| 只用关联的归约 · Incidence | 对任意平面，把问题归约为找到每行每列至多两点的浅任务覆盖。普通 Hughes 平面另有特殊构造。 | [当时的手稿（HTML）](../archive/milestones/incidence/Incidence.html) · [Hughes 构造的共轭交接步骤](../archive/milestones/incidence/HughesHandoff.lean#L13) |
| 稀疏指定任务 · Sparse | 手稿以两层部分配对覆盖 $`q\ln q/\ln\ln q`$ 量级的指定线。第一层随机匹配是纸面证明，有限修补有独立 Lean 声明。 | [当时的手稿（PDF）](../archive/milestones/sparse/Erdos1159-Sparse.pdf) · [有限的浅部分匹配修补](../archive/milestones/sparse/GridRepair.lean#L48) |
| 两层合作 · Cooperative | 手稿把任务量推进到 $`q\ln q/\ln\ln\ln q`$ 量级。后来的 Stage 汇总仍明确保留一般渐近论证的形式化缺口；未达到任意固定正指数的超线性样本规模。 | [当时的手稿（PDF）](../archive/milestones/cooperative/Erdos1159-Cooperative.pdf) · [对实际漏线的局部登记](../archive/milestones/cooperative/Positive.lean#L88) |
| 综合核验 · Stage | 在指定线上允许历史禁点，给出任意平面的两张浅配对命中常比例任务的定理。同时整理了二维线性展形的整批清零和二元经典平面等特殊族；这些构造使用额外结构。 | [Stage 手稿（HTML）](../archive/milestones/stage/Stage.html) · [Stage 归档][stage]内 `README-zh.txt`、`Release-replay.txt`；[一般面定理][history] |
| 首层先行 · TaskPair | 把首层固定在揭示任务之前，证明第二层的线性接手容量。无放回抽样的容错转移给出从局部样本到全局降幂的充分条件；足够多超线性样本上的成功率假设仍待证。 | [当时的两层手稿][pair-paper]；[先固定首层][prefix] · [容错转移][transfer] · [TaskPair 归档][pair]内 `Kernel-replay.txt` |
| 逐点复用 · PointReuse | 利用点线关联选择跨行列的新点，同时给各点登记互不重复的任务。两轮在超线性母集上得到常比例收益；对线性大小的随机样本有正比例全覆盖。 | [逐点复用手稿][reuse-paper]；[几乎全层登记][register] · [两轮][twopass] · [线性样本][sample] |
| 唯一见证与外线障碍 | 把首次登记加强为在整张浅满配对上仍是指定线的唯一命中点。另给出超卵形外线的碰撞恒等式以及若干受限模板的障碍。 | [公开综合手稿][reuse-paper] §§4–7；[唯一见证][private] · [外线恒等式][collisions] · [模板障碍][barrier] |

Stage 的核验日志记录 **863 个声明、644 个定理**，TaskPair 的日志记录 **333 个声明、248 个定理**，两者均为 0 个项目新增公理。首次公开的全库入口重放 **717 个声明、552 个定理**，亦为 0 个项目新增公理。这些数字各自对应所选入口的依赖闭包，不能相加。[Stage 归档][stage] · [TaskPair 归档][pair] · [首次公开的全库重放记录][replay]

**11 月 28 日的本地支线。** `Erdos1159-nonlinear/Manuscript.zh.md`、`Verification.zh.md` 继续研究非线性第二层，区分了特定偶阶经典平面上的书面构造、已核验的三次图坐标结论，以及以相关性上界为假设的转移。该支线未纳入本页冻结的 GitHub 数学成果。

## GitHub 主分支的发布记录

下表给出从主分支首个提交到 `f50e179` 的完整可达提交序列。时间为 Git 提交记录所载北京时间（UTC+8）；这些记录可以定位可查阅的版本，不能确定发现时间或学术优先权。相关公开工作另见[文献与优先权记录](../PRIORITY.md)。

| 北京时间 | 提交 | 可查验的变化 | GitHub Actions |
| --- | --- | --- | --- |
| 11 月 27 日 23:30:12 | [`6a4e46c`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/6a4e46ce0c0da1a417ddc0473b3cad574c28e199) | 首次公开主定理、第二层成果、Lean 工程、全库重放记录与两份历史归档。 | 该版本随附[本地重放记录][replay]。 |
| 11 月 27 日 23:31:07 | [`584f437`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/584f43780bb55530c5280239c9e20b4f94739321) | 加入全库核验工作流，运行源码检查、Lean 构建、内核重放和有限算例。 | [运行 46025627298](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46025627298) |
| 11 月 28 日 01:24:26 | [`bf00c95`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/bf00c955aeb57f63b821dbf14c106fe0a946f538) | 将普遍上界单列成文，提供独立主定理重放记录。 | [运行 46041831703](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46041831703) |
| 11 月 28 日 01:48:47 | [`dec98a3`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/dec98a3315d8ab8994bfdf63fb5c49f8153d2ae7) | 发布五页英文证明与 LaTeX 源文件。 | [运行 46044774041](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46044774041) |
| 11 月 28 日 09:38:20 | [`ab0ed4a`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/ab0ed4a3b86c8a8bde2e9a1c088f9d2b8cbc3ce5) | 英文稿署名 GPT-6.2 Astra。 | [运行 46094130883](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46094130883) |
| 11 月 28 日 10:07:52 | [`a864f4b`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/a864f4b48328a931e3d3d3513e1d215cc70117e3) | 修正 GitHub Markdown 的公式解析和六页中文证明的求和、连乘排版。 | [运行 46096561379](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46096561379) |
| 11 月 28 日 10:11:21 | [`f50e179`](https://github.com/Heinz1729/erdos1159-shallow-blocking/commit/f50e1795d36a11c1b8533d09c360fd50e4bc4e21) | 修正配对手稿的上下标并注明 HTML 阅读方式。本页以此版本为数学成果冻结点。 | [运行 46096848312](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/runs/46096848312) |

## 核验关键节点

在仓库根目录执行以下命令可核对发布顺序，并检查主定理文件从首次公开到冻结点的差异（输出为空）。

```sh
git log --first-parent --reverse --format='%h %aI %s' f50e179
git diff 6a4e46c f50e179 -- lean/FullTheorem.lean
```

在装有 Lean 4.8.0 的环境中，可单独重放主定理及其依赖。运行结果可与[冻结版本的主定理记录](https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/f50e1795d36a11c1b8533d09c360fd50e4bc4e21/checks/Universal-bound-replay.txt#L19)比对。从仓库根目录执行 `python3 checks/verify.py --serial` 则可复核整个当前工程。两份历史归档内有独立的锁文件和重放入口，解压后按各包的 `README-zh.txt` 执行。

```sh
cd lean
lake exe cache get
lake build +FullTheorem
lake env lean --run ReplayProject.lean FullTheorem
```

[main-thm]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/FullTheorem.lean#L45
[grid]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/GridRepair.lean#L48
[patch]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/PatchCover.lean#L102
[history]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/SpectralMain.lean#L62
[prefix]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/PrefixPlane.lean#L14
[transfer]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/HardFamily.lean#L210
[register]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/SampleDiagonal.lean#L76
[twopass]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/TwoPass.lean#L12
[sample]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/ReusePlane.lean#L13
[private]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/PermanentPlane.lean#L14
[collisions]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/CollisionCount.lean#L91
[barrier]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/lean/DirectionTransfer.lean#L13
[replay]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/checks/Kernel-replay.txt#L112
[pair-paper]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/papers/Adaptive-pairs.zh.pdf
[reuse-paper]: https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/6a4e46ce0c0da1a417ddc0473b3cad574c28e199/Manuscript.pdf
[pair]: ../archive/Erdos1159-TaskPair-Research.zip
[stage]: ../archive/Erdos1159-Stage-Research.zip
