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
