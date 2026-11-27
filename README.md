# Erdős 1159 · Shallow blocking sets in finite projective planes

[![Verify finite-plane proofs](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml)

**Partial results on Erdős problem 1159, checked in Lean.** We prove an explicit universal blocking-set bound with leading coefficient $e$. For a prescribed family of missed lines, we also construct a fresh second layer in which many points are each the unique witness for many lines. The fixed-exponent improvement for arbitrary planes remains open. [Problem statement](https://www.erdosproblems.com/1159) · [中文主稿 PDF](Manuscript.pdf) · [HTML 全文](Manuscript.html)

## 两条已核验的主定理

**普遍 $e$ 上界。** 对任意 $q$ 阶有限射影平面，存在点集 $S$，使每条直线 $\ell$ 都满足

$$
1\le |S\cap\ell|\le \left\lceil e\ln q-\tfrac12\ln\ln q+64\right\rceil .
$$

Erdős、Silverman 和 Stein 在 1983 年证明，对每个 $a>2e$ 及充分大的 $q$，可使每线交数小于 $a\ln q$。这里给出首项系数 $e$、负的二阶项和显式加法常数。[1983 年论文，第 255 页](https://www.renyi.hu/~p_erdos/1983-07.pdf) · [普遍界手稿](papers/Universal-bound.zh.pdf) · [Lean 定理](lean/FullTheorem.lean#L45)

**第二层的唯一见证。** 在任意充分大阶的有限射影平面中固定行、列两个方向，给定 $m\ge q$ 条非轴任务线。若历史禁点在每行、每列至多 $q/8$ 个，就能选出一张避开禁点的满配对 $A$，每行每列恰有一点，每条直线与 $A$ 的交数为 $o(\ln q)$。取 $c=1/(6e^3)$，则 $A$ 中至少 $\lfloor c^2q/256\rfloor$ 个点 $p$ 各有至少 $\lfloor cm/(8q)\rfloor$ 条任务线满足 $\ell\cap A=\{p\}$。特别地，当 $m/q\to\infty$，有 $\Omega(q)$ 个点各自是 $\Omega(m/q)$ 条任务线在整张配对上的唯一见证。任务线可以经过历史禁点。[Lean 定理](lean/PermanentPlane.lean#L14)

**固定 $\delta$ 仍未突破。** 对任意平面，在历史全新、两层合计每轴至多两点、每线峰值 $o(\ln q)$ 的约束下，从有 $q^{2-o(1)}$ 条空线的种子把余量普遍压到 $q^{2-\delta}$（某个固定 $\delta>0$），仍待证明。任意平面上每线峰值 $o(\ln q)$ 的阻塞集，以及 Erdős 原问题要求的绝对常数峰值，也仍然开放。

## 其他已核验结果

* **在任意有限射影平面上复用新点。** 若任务数 $m/q\to\infty$ 且每行每列有 $o(q)$ 个禁点，就能让 $q-o(q)$ 个不同点各登记至少 $(e^{-1}-o(1))m/q$ 条任务，各组互不重复。整组点留下至多 $(e^{-1}+o(1))m$ 条漏线，且能补成一张全新浅满配对。任务线允许经过历史禁点。[物理平面主定理](lean/SampleDiagonal.lean)
* **连续两轮的全局余量。** 对任意超线性母集 $H$ 和每轴 $o(q)$ 个历史禁点，根据首层实际漏线构造第二层，两张浅配对合计留下至多 $(e^{-2}+o(1))|H|$ 条。这个结论对整个母集成立。[两轮主定理](lean/TwoPass.lean)
* **一张第二层足以全覆盖的样本。** 从至少 12q 条全线避开历史的真实漏线中抽取 ⌊q/2⌋+⌊q/100000⌋ 条，至少 1/5000 的样本可以全部命中，同时满足全新性、轴占用和全线峰值条件。允许禁板每行每列有 q/8 个点。[任意平面上的定理](lean/ReusePlane.lean)
* **一类自适应第二层有可量化的极限。** 对固定超卵形首层及其全部外线，若第二层模板的峰值 $k=o(q)$、带外全覆盖、异常方向囊括所有割线且没有单点纤维，则依样本换入至多 $(1/4-\xi)q$ 个仿射点仍留下 $\Omega_\xi(q^2/k)$ 条漏线。这包含符合条件的仿射加性置换图。容许一些单点截距时有显式误差项。对任意非线性 q 点层，还给出外线重复关联与共同漏数的精确恒等式。[有限样本障碍](lean/DirectionTransfer.lean) · [单点截距修正](lean/DirectionDefect.lean) · [外线点对与全局判据](lean/CollisionCount.lean)

## 已有工作与重合范围

2026 年 11 月 26 日合并的独立证明覆盖了本项目早期档案中的部分特殊平面结论。对于特征和核域上的维数均有界的线性 spread 平移平面，已有静态常数峰值阻塞集。另一份证明包含同首项系数二次函数图的漏线下界特例。[线性 spread 证明，PR 863](https://github.com/1337isnot1337/solved-conjectures/pull/863) · [多项式图证明，PR 833](https://github.com/1337isnot1337/solved-conjectures/pull/833)

Granet–Joos 在稠密正则二分扩张图中给出了随机完美匹配与指定匹配的交数分布。本轮唯一见证定理允许各行列的历史禁度不同，并同时控制同一张配对上的见证点数、每点独占的任务数及所有直线的峰值。截至 2026 年 11 月 27 日，在已核对的公开材料中未找到相同的联合定理，也未找到与上列普遍 $e$ 界同等或更强的任意平面上界。[Granet–Joos，定理 3.3](https://doi.org/10.1002/rsa.21172) · [检索范围、固定提交与逐项比对](PRIORITY.md)

## 主要文件

| 文件 | 用途 |
| --- | --- |
| [FullTheorem.lean](lean/FullTheorem.lean) | 所有有限射影平面的显式 e ln q − ½ ln ln q + 64 上界，结论含自然数上取整 |
| [PointReuseResults.lean](lean/PointReuseResults.lean) | 可构建的全部公开主定理入口 |
| [先前的两层手稿](papers/Adaptive-pairs.zh.pdf) | 固定第一张配对、允许重复命中及容错抽样转移 |
| [逐步登记的细节](papers/Registration-details.zh.html) · [线性样本的组合计数](papers/Linear-samples.zh.md) | 本轮两个构造的展开证明 |
| [核验记录](checks/Kernel-replay.txt) | Lean 内核重放、声明数及项目新增公理数 |
| [历史包](archive/README.md) | 旧版的原始字节与校验值 |

## Reproduce

Install Lean through elan and Python 3, then run the following from the repository root. The toolchain is Lean 4.8.0. The Mathlib revision and transitive dependencies are recorded in `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get
cd ..
python checks/verify.py
```

The script checks source hashes and proof placeholders, builds every local proof module, replays its declarations in the kernel, and runs two independently coded small-plane enumerations. Standard foundations are propositional extensionality, classical choice and quotient soundness. Independent review of statement fidelity and novelty is welcome.

The research question and constraints were directed by a human. AI contributed to the mathematics, exposition and Lean proofs.
