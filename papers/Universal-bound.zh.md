# 有限射影平面上阻塞集的最大线交数

在有限射影平面 $\Pi$ 中，与每条直线都相交的点集称为阻塞集。对每个阻塞集 $S$ 求最大线交数 $\max_\ell |S\cap\ell|$，再对所有 $S$ 取最小值，记为 $d(\Pi)$。Erdős 第 1159 题问，是否存在一个常数可以同时控制所有有限射影平面的 $d(\Pi)$。[问题陈述](https://www.erdosproblems.com/1159)

**定理。** 对任意阶为 $q$ 的有限射影平面 $\Pi$，都有

$$
d(\Pi)\le \left\lceil e\ln q-\tfrac12\ln\ln q+64\right\rceil .
$$

这里 $\ln$ 为自然对数。定理适用于每个允许的阶 $q\ge2$，包括非 Desargues 平面。Erdős、Silverman 和 Stein 在 1983 年证明，对每个 $c>2e$ 及充分大的 $q$，有 $d(\Pi)<c\ln q$。本定理把这条普遍上界的首项系数降为 $e$，并给出负二阶项和显式加法常数。最优增长率以及原问题中的绝对常数仍待确定。[1983 年论文，第 255 页推论](https://www.renyi.hu/~p_erdos/1983-07.pdf#page=9) · [六页完整证明 PDF](Universal-bound.zh.pdf) · [Lean 主定理](../lean/FullTheorem.lean#L45)

## 为什么出现负的二阶项

写 $L=\ln q$，$`t=\lceil eL-\tfrac12\ln L+64\rceil`$。由 $\ln L\le L-1$ 知 $t\ge64$ 且 $t\ge L$。当 $2\le q<64$ 时，取全部点即可。以下设 $q\ge64$，独立地以概率 $p=L/(q+1)$ 选点，得到 $A$。每条线上平均有 $L$ 个选点。

设 $`X\sim\mathrm{Bin}(n,p)`$，其中 $(q+1)/2\le n\le q+1$。令 $D=1+(e-1)p$、$`a=ep/D`$。二项式概率公式给出 $`\Pr(X=j)=D^n e^{-j}\Pr(\mathrm{Bin}(n,a)=j)`$。方差为 $\sigma^2>0$ 的二项变量在任一整数上的概率至多为 $1/(2\sigma)$。这里 $p\le1/8$、$`p\le a\le1/2`$，故倾斜后的方差至少为 $L/4$。于是

$$
\Pr(X=j)\le A_0e^{t-j},\qquad
A_0=\frac{\exp((e-1)L-t)}{\sqrt L}\le \frac{e^{-64}}{q}.
$$

阈值 $eL$ 使指数部分出现 $e^{-L}=1/q$。从阈值减去 $\tfrac12\ln L$ 后，多出的因子 $\sqrt L$ 恰与单点概率界中的分母抵消。分别对上式求和，对任意整数 $w\ge0$ 得到下列三个估计，其中 $u_+=\max(u,0)$。[二项单点界](../lean/Atom.lean#L142) · [三项估计](../lean/Atom.lean#L444)

$$
\mathbb E[(X+w-t)_+]\le A_0e^w,\qquad
\Pr(X>t)\le A_0,\qquad
\mathbb E[4^{\min(X,t)-t}]\le4A_0.
$$

## 裁剪后还剩多少条空线

给定 $A$，对每条线从其 $h$ 个选点中均匀保留 $\min(h,t)$ 个，各线的选择相互独立。删去至少被一条线剔除的点，得到 $S_0$。每线至多有 $t$ 个 $S_0$ 点。困难是一条原先非空的线可能失掉所有选点，因为经过这些点的其他直线也会裁剪。[裁剪定义](../lean/Trim.lean#L62)

固定基线 $J$ 和它的确切选点集，记 $s=|A\cap J|$。若 $s\le t$，基线保留全部选点。令 $K=\lfloor L/4\rfloor$，在其中指定 $k=\min(s,K)$ 个点。若基线最终变空，就必须为每一点找到一条将它剔除的其他线。这样的指派至多有 $q^k$ 种。同一指派中的见证线两两不同，因为它们各自在 $J$ 上只有一个点。

固定指派 $H_1,\ldots,H_k$。记 $C$ 为 $J$ 外属于至少两条见证线的点集，有 $|C|\le k^2$。给定 $A\cap C$ 后，令 $w_i=1+|A\cap C\cap H_i|$。其余只属于 $H_i$ 的位置数在 $q+1-k$ 与 $q$ 之间，这些位置上的选点数 $X_i$ 相互独立。一条线上剔除其指定选点的概率为 $`(h-t)_+/h\le(h-t)_+/t`$。由上节的超额期望界，整组指派同时见证删除的条件概率至多为 $(A_0/t)^k\exp(\sum_iw_i)$。

若有 $m_z$ 条见证线经过公共点 $z$，则各公共点的独立选取给出

```math
\mathbb E\exp\!\left(\sum_i w_i\right)
=e^k\prod_{z\in C}\bigl(1+p(e^{m_z}-1)\bigr)
\le \exp(k+pk^2e^k).
```

由 $k\le L/4$ 得 $pk^2e^k\le (L^3/16)e^{-3L/4}\le4e^{-3}<1/4$。记 $\rho=e^{-63}/t$，合并全部指派，得 $s\le t$ 时基线变空的条件概率至多为 $e^{1/4}\rho^{\min(s,K)}$。对 $`s\sim\mathrm{Bin}(q+1,p)`$ 取平均，在 $s>t$ 时用平凡界 $1$，得到

$$
\Pr(S_0\cap J=\varnothing)
\le A_0+e^{1/4}\big[(1-p+p\rho)^{q+1}+\rho^K\big]
\le \frac{3}{2q}.
$$

最后一步使用 $L\rho\le1/16$ 和 $K\ge L/8$，括号中两项分别至多为 $16/(15q)$ 和 $q^{-7}$。[见证线估计](../lean/IncidenceBounds.lean#L38) · [空线概率界](../lean/EmptyNumeric.lean#L122)

## 在同一上限内补齐空线

令 $M$ 为 $S_0$ 的空线数，并令 $\Phi(S)=\sum_J 4^{|S\cap J|-t}$。每条达到上限的线贡献 $1$。全平面有 $N=q^2+q+1\le2q^2$ 条线，故 $\mathbb E M\le3q$。每条线裁剪后的权重至多为 $4^{\min(|A\cap J|,t)-t}$，故 $\mathbb E\Phi(S_0)\le4NA_0\le8qe^{-64}$。由于 $M/(8q)+\Phi(S_0)/(20qe^{-64})$ 的期望小于 $1$，存在同一个 $S_0$ 满足 $M\le8q$ 和 $\Phi(S_0)\le20qe^{-64}$。[种子存在性](../lean/Trim.lean#L418)

取当前一条空线 $J$。只要 $\Phi(S)<q/2$，达到上限的线就少于 $q/2$ 条。它们各自至多排除 $J$ 上一个点，因此至少有 $q/2$ 个安全点可供选取。对每个安全点，计算经过它的所有 $J$ 以外直线的权重和。每条这样的线至多被计一次，故能选到权重和不超过 $2\Phi(S)/q$ 的点 $x$。加入它后，经过它的线权重变为原来的四倍，故

```math
\Phi(S\cup\{x\})\le (1+6/q)\Phi(S)+3\cdot4^{-t}.
```

每步至少消去一条空线。由 $(1+6/q)^{8q}\le e^{48}$ 和 $t\ge64$，前 $8q$ 步的势都至多为 $`e^{48}(20qe^{-64}+24q\,4^{-t})\le44qe^{-16}<q/2`$。归纳下去，全部空线都能修补完毕，每条线始终至多含 $t$ 个选点。定理得证。[单步修补](../lean/PlaneRepair.lean#L55) · [迭代终止](../lean/PlaneRepair.lean#L244)

## 适用范围与形式化核验

证明还适用于任意有限集合族，只需每个区组有 $q+1$ 个点，任何两个不同区组至多交于一点，每点至多属于 $q+1$ 个区组，且区组总数至多为 $q^2+q+1$。对 $q\ge2$，同一个整数 $t$ 就能控制此集合族的最大交数，并保证所有区组被命中。[集合族定理](../lean/FullTheorem.lean#L14)

射影平面版本直接使用 mathlib 的点、线、关联关系及有限非退化射影平面公理。结论以同时属于 $S$ 和指定直线的点数表示。主定理的公理输出仅含 Quot.sound、propext 和 Classical.choice。[从射影平面到集合族](../lean/StandardPlane.lean#L26) · [主定理公理输出](../checks/Local-verify.txt#L235) · [独立内核重放](../checks/Universal-bound-replay.txt)
