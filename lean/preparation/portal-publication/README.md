# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eventual absence of a coefficientwise greatest tree (Mukherjee–Ray, Conjecture 6.1)

## Original statement

    For natural numbers \(n\) and \(p\), let \(\mathcal T_{n,p}\) be the class of finite trees with \(n\) vertices and \(p\) leaves. For a tree \(T\), write \(Z_C(T;k)\) for the number of its connected zero forcing sets of size \(k\).
    
    For every \(p\ge 5\), there exists an integer \(N\) depending only on \(p\) such that, for every \(n\ge N\), there is no tree \(T\in\mathcal T_{n,p}\) satisfying
    \[
    Z_C(U;k)\le Z_C(T;k)\qquad\text{for every }U\in\mathcal T_{n,p}\text{ and }1\le k\le n.
    \]

## Source or original work

    Sanjay Mukherjee and Papi Ray, On the connected zero forcing polynomial of finite trees, arXiv:2611.10985v2 (2026). §6, Conjecture 6.1, first sentence (p. 24). The opening of §5.2 (p. 16) states the condition as absence of any tree dominating all competitors coefficientwise.

## Definitions and assumptions

    The trees are simple and undirected, and a leaf is a vertex of degree one. A vertex set \(S\) is a connected zero forcing set if it induces a connected subgraph and, starting with exactly \(S\) colored, repeated steps in which a colored vertex colors its unique uncolored neighbor can color the entire tree. The counts \(Z_C(T;k)\) are the coefficients of the connected zero forcing polynomial. All coefficients outside \(1\le k\le n\) vanish, so the Lean comparison ranges over all natural degrees.
