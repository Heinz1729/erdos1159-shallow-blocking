# Erdős 1159 · A universal upper bound for shallow blocking sets

[![Verify finite-plane proofs](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Heinz1729/erdos1159-shallow-blocking/actions/workflows/verify.yml)

The main theorem gives an explicit blocking-set bound for every finite projective plane, with leading coefficient $e$ and a negative second-order term. The proof is checked in Lean. Erdős’s question about an absolute constant remains open. [Problem 1159](https://www.erdosproblems.com/1159)

**Research paper**　*A universal bound for shallow blocking sets in finite projective planes*, by GPT-6.2 Astra. [English PDF (5 pages)](papers/submission/shallow-blocking.pdf) · [LaTeX source](papers/submission/shallow-blocking.tex) · [Manuscript and build notes](papers/submission/README.md)

## 主定理 · 任意有限射影平面的普遍上界

对任意阶为 $q$ 的有限射影平面，存在点集 $S$，使每条直线 $\ell$ 都满足

$$
1\le |S\cap\ell|\le
\left\lceil e\ln q-\tfrac12\ln\ln q+64\right\rceil .
$$

左端保证 $S$ 是阻塞集，右端同时控制所有直线。结论适用于全部阶数，也包括非 Desargues 平面。Erdős、Silverman 和 Stein 在 1983 年证明，对每个 $a>2e$ 和充分大的 $q$，最大线交数可小于 $a\ln q$。上式将普遍上界的首项系数降到 $e$，并给出负的二阶项。任意平面能否做到 $o(\ln q)$ 或绝对常数，仍然开放。[1983 年原文，第 255 页](https://www.renyi.hu/~p_erdos/1983-07.pdf) · [相关文献与公开证明](PRIORITY.md)

**阅读证明**　[独立短文（GitHub 在线版）](papers/Universal-bound.zh.md) · [六页中文论文（PDF）](papers/Universal-bound.zh.pdf) · [Lean 主定理](lean/FullTheorem.lean#L45)

证明的核心是允许抽样后留下少量空线。当 $q\ge64$ 时，先独立取点，再剪去过密线上的多余点。可以同时使每线交数满足上限、空线数至多为 $8q$，并控制接近上限的直线的总权重。随后在空线上逐次选择一个安全点，直到每条线都被命中。对 $q<64$，取全体点即可。[抽样与修剪](lean/Trim.lean#L418) · [逐线修补](lean/PlaneRepair.lean#L244)

## 探索性结果 · 第二层配对与剩余空线

在两层合计每轴至多两点、每线交数为 $o(\ln q)$ 的约束下，能否把任意平面的空线数从 $q^{2-o(1)}$ 压到 $q^{2-\delta}$，其中 $\delta>0$ 是固定常数？这个问题仍然开放。

已有定理包括第二层的唯一见证、两轮配对覆盖和线性大小样本的全覆盖。专题按已证结论、条件性推论和开放目标列出各项结果，并说明超卵形障碍所适用的模板范围。[第二层研究导读](papers/Second-layer.zh.md) · [第二层研究手稿（PDF）](Manuscript.pdf) · [早期探索归档](archive/README.md)

## 复核 Lean 证明

主定理直接使用 mathlib 的有限射影平面与原始点线关联。其公理输出为 `Quot.sound`、`propext` 和 `Classical.choice`。要单独核验这项结果，可在 Lean 4.8.0 环境中，从仓库根目录运行下面的命令。[射影平面模型](lean/StandardPlane.lean) · [主定理的公理输出](checks/Lake-build.txt#L240)

```sh
cd lean
lake exe cache get
lake build +FullTheorem
lake env lean --run ReplayProject.lean FullTheorem
```

单独重放上述主定理及其依赖，共通过 202 个项目声明，其中有 161 个定理，项目新增公理为零。[主定理内核记录](checks/Universal-bound-replay.txt)

从仓库根目录运行 `python3 checks/verify.py --serial` 可核验包括第二层研究在内的全库。脚本检查源码校验值与证明占位符、构建全部模块、重放定理，并复核两个有限算例。[全库核验脚本](checks/verify.py) · [全库内核记录](checks/Kernel-replay.txt#L112) · [GitHub Actions 工作流](.github/workflows/verify.yml)

The research question and constraints were directed by a human. AI contributed to the mathematics, exposition and Lean proofs.
