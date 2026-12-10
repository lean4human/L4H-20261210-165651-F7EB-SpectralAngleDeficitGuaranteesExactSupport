# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cycle-deficit guarantees for spectral angles with exact support

## Original statement

    Section 5.2 gives two sufficient conditions for full spectral-angle realizability when permitted edge weights may vanish. For a finite directed graph with a chosen spanning directed cycle, consider the following tests.
    
    1. The greatest common divisor of the deficits satisfies $d\mid N$.
    2. The number $m$ of distinct deficits satisfies $m>\left\lfloor (N-1)/\nu(N)\right\rfloor$.
    
    When every prescribed edge must have nonzero weight, does at least one of these two tests still guarantee full spectral-angle realizability for every such graph? Full realizability means that for every angle $0<\theta<\pi$ there exists a real matrix $A$ of exact support with $e^{i\theta}\in\sigma(A)$, where $i$ is the imaginary unit and $\sigma(A)$ is the complex spectrum.

## Source or original work

    Jonas Michel, Fearghal O’Donncha, and Biswajit Basu, Spectral-Angle Realizability in Topology-Constrained Matrix Families, arXiv:2612.12926v1, 8 December 2026, doi:10.48550/arXiv.2612.12926. §6, final paragraph on permitted edge weights, applied to the two sufficient conditions in §5.2. See §2.1 for the matrix convention and the spectral-angle definition.

## Definitions and assumptions

    Let $N\ge 2$ and let $C_N$ be the directed cycle $1\to 2\to\cdots\to N\to 1$. The graph $G$ consists of $C_N$ and a nonempty set $F$ of distinct additional arcs. Self-loops are permitted.
    
    For an additional arc $e=(u\to v)$, adjoining $e$ to the directed path from $v$ to $u$ along $C_N$ forms a cycle of length $\ell_e<N$. Use the path of length zero for a loop. The deficits and their statistics are
    $$
    \begin{aligned}
    \delta_e&=N-\ell_e,\quad d=\gcd\{\delta_e:e\in F\},\\
    m&=\left|\{\delta_e:e\in F\}\right|,\quad \nu(N)=\min\{q\in\mathbb{Z}_{>0}:q\nmid N\}.
    \end{aligned}
    $$
    
    Exact support means $A_{vu}\ne 0$ if and only if $u\to v$ is an arc of $G$. Allowed nonzero weights may have either sign. Angles are in radians and the matrix may depend on the angle. Scaling by a positive number preserves exact support, so the unit radius is equivalent to any prescribed positive radius.
