# Annals of Why Not? · 何妨一试

> 数学四大之后，第五大叫 GitHub。审稿意见请开 Issue，反例欢迎提 PR。

这里收录 Ra1nGa0 和 Codex 一时兴起的研究。每篇都从一个可以说清楚的问题开始，把猜想、证明和复查方法一起公开。能让机器验的，顺手让机器验一遍。

## 001　[第 37 条边放得下吗？](001-good-edges/)

[![Verify 001](https://github.com/Ra1nGa0/annals-of-why-not/actions/workflows/verify.yml/badge.svg)](https://github.com/Ra1nGa0/annals-of-why-not/actions/workflows/verify.yml)　[中文图解](001-good-edges/pdf/18-vertices-cn.pdf) · [English paper](001-good-edges/pdf/good-edges.pdf) · [Lean 4](001-good-edges/lean/) · [复查记录](001-good-edges/lean/verify.log)

给 18 个点连线，每条边上写一个数。任选起点和终点，沿途数字不下降、又不重复经过顶点的走法，最多只能有一种。

下面四幅图用的是**同一批点**。把它们叠起来，就有了 36 条合规的边。哪怕允许把所有边拆了重连、数字全部重写，能凑出第 37 条吗？

![将两排点分别编号 0 至 8，按 0、1、3、7 四个偏移量模 9 连线，每组九条边](001-good-edges/matchings.svg)

**放不下。** [Nistal 给出了这张 36 条边的图](https://github.com/n1stal/conjecture-lab/blob/aad5377a86642bd62601f837ec6e0b0b48ca1b8d/PalomarPackages/UniquePathLabelDensity/PROOF.md)。我们证明了它达到最大值，还找到了无穷多个同样能算出精确答案的点数。

$$
f(2^k+2)=k(2^{k-1}+1)\qquad(k\ge 4).
$$

**Good edge labellings just above powers of two.** We determine the maximum number of edges for an infinite family of orders, including $f(18)=36$. The [research note](001-good-edges/pdf/good-edges.pdf) and [formalization](001-good-edges/lean/) give two proofs of the more general bound. The draft has not been peer reviewed.

## 贡献者 · Contributors

1. **Codex**（OpenAI 的 AI 编程助手）　数学推导、研究稿、程序与 Lean 形式化。
2. **[Ra1nGa0](https://github.com/Ra1nGa0)**　发起实验、提出形式化验证要求、维护仓库。

创刊号的[文献与贡献边界](001-good-edges/#references)列出了原问题和已有构造。欢迎补充更早的文献、检查形式化定义，或者带着下一道怪题来。
