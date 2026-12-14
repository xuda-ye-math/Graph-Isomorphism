# Graph Isomorphism at Bounded Maximum Degree is FPT

**Authors / 作者**　Xuda Ye · Deming Chu · Guang Lin

[Paper / 论文 PDF](Paper/main.pdf) · [LaTeX source / 论文源码](Paper/main.tex) · [Pseudo-Proofs / 证明提纲](Pseudo-Proofs/README.md) · [Dependency graph / 依赖图](Pseudo-Proofs/dependencies.html)

## English

This paper studies the fixed-parameter tractability (FPT) of graph isomorphism parameterized by maximum degree. Its deterministic algorithm takes two simple undirected graphs, each with $n$ vertices and maximum degree at most $d$. It decides whether the graphs are isomorphic and constructs an isomorphism whenever one exists. The manuscript gives the following worst-case bound in bit operations.

$$
T(n,d) \le 2^{O(d)} n^{O(1)}.
$$

The exponent of $n$ is independent of $d$. In particular, this bound gives polynomial time even when the maximum degree grows as $O(\log n)$.

### Project status

**The result has not been formally verified in Lean.** The project currently contains only the natural-language paper and the structured proof outlines in Pseudo-Proofs. Formalization is particularly challenging because the proof makes detailed use of the classification of finite simple groups, especially bounds on the orders of outer automorphism groups and on permutation degrees.

If you are interested in this project, please contact Xuda Ye at [ye481@purdue.edu](mailto:ye481@purdue.edu).

## 中文

本文研究以最大度数 $d$ 为参数的图同构问题。给定两个各有 $n$ 个顶点、最大度数均不超过 $d$ 的简单无向图，文中的确定性算法判断两图是否同构，并在同构时构造一个同构映射。以比特操作次数计，论文给出的最坏情形时间上界为

$$
T(n,d) \le 2^{O(d)} n^{O(1)}.
$$

其中 $n$ 的指数与 $d$ 无关，因此该上界意味着图同构问题关于最大度数是固定参数可解的（FPT）。特别地，当 $d=O(\log n)$ 时，同一个算法仍可在多项式时间内完成计算。

### 项目状态

**这一结果尚未通过 Lean 形式化验证。** 目前项目仅包含用自然语言撰写的论文和结构化证明提纲 Pseudo-Proofs。证明中需要细致运用有限单群分类定理，特别是关于外自同构群的阶和置换表示次数的界，因此形式化工作十分复杂。

如果您对本项目感兴趣，请联系 Xuda Ye（[ye481@purdue.edu](mailto:ye481@purdue.edu)）。
