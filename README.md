# Graph Isomorphism at Bounded Maximum Degree is FPT

**Authors / 作者**　Xuda Ye · Deming Chu · Guang Lin

[Paper / 论文 PDF](Paper/main.pdf) · [LaTeX source / 论文源码](Paper/main.tex) · [Pseudo-Proofs / 证明提纲](Pseudo-Proofs/README.md) · [Paper dependency graph / 论文依赖图](Pseudo-Proofs/dependencies.html)

[Lean M1 / 形式化第一阶段](Lean-M1/README.md) · [Main theorem / 主定理](Lean-M1/Isomorphism/FPT.lean) · [Lean dependency graph / Lean 依赖图](Lean-M1/dependencies.html#proof/Main) · [Verification / 复验方法](Lean-M1/README.md#verification)

## English

This paper studies the fixed-parameter tractability (FPT) of graph isomorphism parameterized by maximum degree. Its deterministic algorithm takes two simple undirected graphs, each with $n$ vertices and maximum degree at most $d$. It decides whether the graphs are isomorphic and constructs an isomorphism whenever one exists. The manuscript gives the following worst-case bound in bit operations.

$$
T(n,d) \le 2^{O(d)} n^{O(1)}.
$$

The exponent of $n$ is independent of $d$. In particular, this bound gives polynomial time even when the maximum degree grows as $O(\log n)$.

### Formalization status

**Milestone 1 (M1) is complete.** Assuming the [classification of finite simple groups (CFSG)](Lean-M1/GITheory/FPT/Classification.lean), Lean has verified that graph isomorphism is FPT in the maximum degree. The [main theorem](Lean-M1/Isomorphism/FPT.lean) proves that a single deterministic program decides isomorphism and produces a witness on positive instances in time $f(d) \cdot (n+2)^c$, where $f$ is computable and $c$ is an absolute constant.

**The paper is not yet fully formalized in Lean.** M1 takes CFSG as an explicit hypothesis. The stronger $2^{O(d)} n^{O(1)}$ bound in the paper remains to be verified in Lean.

If you are interested in this project, please contact Xuda Ye at [ye481@purdue.edu](mailto:ye481@purdue.edu).

## 中文

本文研究以最大度数 $d$ 为参数的图同构问题。给定两个各有 $n$ 个顶点、最大度数均不超过 $d$ 的简单无向图，文中的确定性算法判断两图是否同构，并在同构时构造一个同构映射。以比特操作次数计，论文给出的最坏情形时间上界为

$$
T(n,d) \le 2^{O(d)} n^{O(1)}.
$$

其中 $n$ 的指数与 $d$ 无关，因此该上界意味着图同构问题关于最大度数是固定参数可解的（FPT）。特别地，当 $d=O(\log n)$ 时，同一个算法仍可在多项式时间内完成计算。

### 形式化进展

**第一阶段（M1）已完成。** 在[有限单群分类定理（CFSG）](Lean-M1/GITheory/FPT/Classification.lean)的假设下，Lean 已验证以最大度数为参数的图同构问题属于 FPT。[主定理](Lean-M1/Isomorphism/FPT.lean)证明，存在一个统一的确定性程序，能在 $f(d) \cdot (n+2)^c$ 时间内判定同构性，并在两图同构时给出同构映射。其中 $f$ 是可计算函数，$c$ 是绝对常数。

**论文尚未在 Lean 中完全形式化。** M1 将有限单群分类定理作为显式假设。论文中更强的 $2^{O(d)} n^{O(1)}$ 时间上界仍有待 Lean 验证。

如果您对本项目感兴趣，请联系 Xuda Ye（[ye481@purdue.edu](mailto:ye481@purdue.edu)）。
