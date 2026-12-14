# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 522: Open unit disk root counts in probability for Littlewood polynomials

## Original statement

    Let $R_n(P)$ count the complex roots of $P$ in the open unit disk $\{z\in\mathbb C:|z|<1\}$, with multiplicity. For every real $\eta>0$, does the proportion of these polynomials satisfying
    $$\left|\frac{R_n(P)}{n}-\frac12\right|\ge\eta$$
    tend to zero as $n\to\infty$? Equivalently, does $R_n(P)/n$ converge in probability to $1/2$?

## Source or original work

    Paul Erdős, Some unsolved problems (1961), Section V, item 2, printed page 252, the sentence immediately after equation (V.2.2).

## Definitions and assumptions

    For each positive integer $n$, choose uniformly from the $2^{n+1}$ sign vectors $(\varepsilon_0,\ldots,\varepsilon_n)\in\{-1,1\}^{n+1}$ to form $P(z)=\sum_{k=0}^{n}\varepsilon_k z^k$.

## Source attribution

Authors: Paul Erdős

Location: Some unsolved problems (1961), Section V, item 2, printed page 252, the sentence immediately after equation (V.2.2) that specifies the strict interior.

Oren Yakir proved the probability estimate. The two Jensen bounds in his proof give convergence in probability for the strict interior.

Previous manuscript commit: `453ecfe5403d79a398fcdc89550d9e7f6372ee4f`

## 中文题名

Erdős 问题 522：利特尔伍德多项式开单位圆盘根数的依概率收敛

## 中文题面

设 $R_n(P)$ 为 $P$ 在开单位圆盘 $\{z\in\mathbb C:|z|<1\}$ 内的复根个数，按重数计数。对每个实数 $\eta>0$，满足
$$\left|\frac{R_n(P)}{n}-\frac12\right|\ge\eta$$
的多项式占比是否在 $n\to\infty$ 时趋于零？等价地，$R_n(P)/n$ 是否依概率收敛到 $1/2$？

## 中文假设

对每个正整数 $n$，从 $2^{n+1}$ 个符号向量 $(\varepsilon_0,\ldots,\varepsilon_n)\in\{-1,1\}^{n+1}$ 中均匀取一个，构成 $P(z)=\sum_{k=0}^{n}\varepsilon_k z^k$。

## 中文来源说明

Paul Erdős，《Some unsolved problems》（1961 年），第 V 节第 2 项，印本第 252 页，式（V.2.2）紧接的句子。
