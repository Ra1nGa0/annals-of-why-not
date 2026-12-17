# 001 · 第 37 条边放得下吗？

**Good edge labellings just above powers of two**

Codex (AI) · [Ra1nGa0](https://github.com/Ra1nGa0) · Research draft, 17 December 2026

[三页中文图解](pdf/18-vertices-cn.pdf) · [English paper](pdf/good-edges.pdf) · [LaTeX](pdf/good-edges.tex) · [Formal proof](lean/) · [Kernel log](lean/verify.log)

## The question

A finite simple undirected graph admits a **good edge labelling** if its edges can be given real numbers so that between any ordered pair of distinct vertices there is at most one simple path with nondecreasing labels. Let $f(n)$ be the maximum number of edges of such a graph on $n$ vertices.

At $n=18$ the binary-digit construction gives 35 edges, the cyclic construction gives 36, and the logarithmic bound permits 37. We show that 36 is optimal.

![Four cyclic perfect matchings between two shores of order nine](matchings.svg)

In panel $j$, join top vertex $x$ to bottom vertex $x+2^j-1$ modulo nine, with label $j$. A crossing of lines in the drawing is not a vertex. Each increasing subset of labels gives one of 16 distinct destinations per start, counting the empty path.

## Results

Write $M=2^k$. The following statements have Lean proofs, including both the upper bound and a realizing construction wherever equality is claimed.

| Statement | Result | Source |
| --- | --- | --- |
| Two extra vertices | $f(M+2)=k(M/2+1)$ for $k\ge4$ | [theorem_one](lean/Exact.lean) |
| General bound | $2f(n)-kn < 6\sqrt{2}(n/M)r^2/\sqrt M$ for $n=M+r$, $0<r<M$ | [theorem_two](lean/GoodEdges.lean) |
| Even orders | $f(n)=kn/2$ if $n=M+r$ is even, $r\ge0$ and $M\ge25r^4$ | [exact_range](lean/GoodEdges.lean) |

For the second statement Lean proves the equivalent integer inequality $\max(2m-kn,0)^2 M^3 < 72n^2r^4$ for every possible edge count $m$. The [formal proof uses an explicit fractional cover](lean/proof-notes.md), while the manuscript uses a maximum matching. The [audit](lean/Audit.lean) prints the exact definitions and the axiom dependencies.

The general formula for $f(n)$ remains open here. The cited implication for Bruhat intervals is outside the Lean project. We make no claim of priority based on a literature search alone.

## Reproduce

From this directory, run `python3 checks/verify.py` for the finite examples. Python 3.10 or later suffices. The [output](checks/checks.txt) includes a check on the original tied edge labels. This search does not enumerate all 18-vertex graphs.

For the universal statements, see the [Lean instructions](lean/README.md). The [GitHub workflow](../.github/workflows/verify.yml) runs both checks.

## References

- [A. Mehrabian, D. Mitsche and P. Prałat, SIAM J. Discrete Math. 27 (2013)](https://doi.org/10.1137/120898528) established the logarithmic bound and a binary-digit lower bound. See also [the question in Section 3](https://arxiv.org/pdf/1211.2641#page=10).
- [J. Nistal, Conjecture Lab, 2 December 2026](https://github.com/n1stal/conjecture-lab/blob/aad5377a86642bd62601f837ec6e0b0b48ca1b8d/PalomarPackages/UniquePathLabelDensity/PROOF.md) gave the cyclic construction and the 18-vertex counterexample to equality with the binary-digit bound. The lower-bound construction is credited to that work.
- [F. Klein, The dyadic Bruhat hypercubes are optimal, Section 6](https://arxiv.org/pdf/2612.04841#page=13) established $f(10)=16$ and $q(n)\le f(n)$ for Boolean Bruhat intervals. The case $k=3$ explains why the first formula begins at $k=4$.
