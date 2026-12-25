# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye · Deming Chu · Guang Lin** · Purdue University

[Project homepage](https://xuda-ye-math.github.io/Graph-Isomorphism/) · [Related paper](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/)

## English

Graph isomorphism is **fixed-parameter tractable in the maximum degree**.

[**Theorem 1**](Paper/main.pdf#page=13). Suppose two simple undirected graphs each have $n$ vertices and maximum degree at most $d$. Our deterministic algorithm decides whether the graphs are isomorphic and returns one isomorphism if they are. In either case, it returns **a generating set for each graph’s full automorphism group**.

For $n\ge 2$ and $d\ge 1$, the worst-case number of bit operations satisfies

$$
T(n,d) \le d^{O(\log d)}n^{O(1)}.
$$

The two graphs are the only inputs. The exponent of $n$ is independent of $d$, so $d\le 2^{O(\sqrt{\log n})}$ suffices for [polynomial time](Paper/main.pdf#page=15). The algorithm also works for disconnected graphs.

If $\sigma$ is an isomorphism from $G$ to $H$, all such isomorphisms form the coset $\mathrm{Aut}(G)\sigma$ when maps are composed from left to right.

### Recent results

**22 December 2026 · Quantum FPT.** [Arunachalam, Dutt and Schatzki](https://arxiv.org/abs/2612.37693v1) give a bounded-error quantum decision algorithm with the same $d^{O(\log d)}n^{O(1)}$ dependence as our classical bound. Their [Section 5](https://arxiv.org/pdf/2612.37693v1#page=26) suggested a way to simplify our proof. A failed comparison can yield one restriction on the candidates. We keep all matches in a smaller coset and repeat on the same partition.

**23 December 2026 · Unrestricted graphs.** [Hajiaghayi and JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.pdf) give a deterministic $n^{O(\log n/(\log\log n)^{1/6})}=n^{o(\log n)}$ bound. This improves the dependence on $n$ for general graphs. It does not by itself give fixed-parameter tractability in $d$. Their [Appendix Z](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.tex#L32353-L32390) combines the unrestricted result with our Theorem 1 for a degree-sensitive decision bound.

### Reading the proof

The [320-page manuscript](Paper/main.pdf) has six parts, 24 chapters and two appendices. For a concrete example, compare the [two drawings of the Petersen graph](Paper/main.pdf#page=14) with the [387-bit output](Paper/main.pdf#page=290) describing all 120 isomorphisms. The table uses printed page numbers.

| Where to start | What to look for |
| --- | --- |
| [Chapter 1](Paper/chapters/01-introduction.tex), pp. 1–8 | [Theorem 1](Paper/main.pdf#page=13) gives the full output and bit cost. [Table 1.2](Paper/main.pdf#page=16) compares the time bounds. |
| [Chapter 3](Paper/chapters/03-graph-reduction.tex), pp. 18–34 | At most $4n^2$ string stabilizations suffice to compare the components and recover both groups. |
| [Chapters 8–11](Paper/main.pdf#page=138), pp. 127–148 | Find one restriction by extending a map from a root or comparing row corrections modulo a common translation. [Lemma 11.6](Paper/main.pdf#page=156) gives a splitting or a small permutation action with a controlled kernel. |
| [Chapter 12](Paper/chapters/12-intersection.tex), pp. 149–155 | [Cut at $\sqrt{s}$](Paper/main.pdf#page=162) and [group the blocks by parent](Paper/main.pdf#page=163) to bound the recursive degrees. [Theorem 12.10](Paper/main.pdf#page=166) transfers the local cost to graphs. [Theorem 12.11](Paper/main.pdf#page=166) gives the first degree factor $2^{O(d\log(d+2))}$. |
| [Chapter 16](Paper/chapters/16-radical-lifting.tex), pp. 208–216 | Comparing subspaces brings the factor down to $2^{O(d)}$ in [Theorem 16.14](Paper/main.pdf#page=227). |
| [Part VI](Paper/main.pdf#page=228), Chapters 17–24, pp. 217–280 | Refining coordinates and changing groups give the factor $d^{O(\log d)}$. The [proof of Theorem 1](Paper/main.pdf#page=289) concludes on p. 278. |

The last step uses the string isomorphism algorithm of Hajiaghayi and JafariRaviz, [preprint v2, Proposition 7.2](https://arxiv.org/pdf/2611.01399v2#page=24). [Proposition 4.15](Paper/main.pdf#page=56) specifies the inputs and outputs used in the paper.

The [proof outline](Pseudo-Proofs/README.md#reading-order) has 70 numbered files in twelve chapters and a bibliography. Start at the [graph theorem](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main) or use the [offline reader](Pseudo-Proofs/dependencies.html) to search 425 mathematical entries and 35 references. Each entry links to its prerequisites, the results that use it and the corresponding PDF pages. Keep `Paper/` and `Pseudo-Proofs/` side by side for local PDF links.

### Lean verification

The Lean 4 verification of [Theorem 1](Paper/main.pdf#page=13) has two parts.

1. **Graph isomorphism using `GI.CFSG`.** The [graph theorem](Lean/Integration/LogSquared/Main.lean#L30-L43) verifies the time bound and all outputs for every legal adjacency-list encoding of two graphs of the same order. [GI.log](Lean/GI.log)
2. **Deriving `GI.CFSG` from AxiomMath.** The [Equivalence module](Lean/Equivalence/Classification.lean#L19-L24) derives the exact classification hypothesis from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG). It supplies that proof to obtain the [final theorem](Lean/Equivalence/Main.lean#L25-L34). [CFSG.log](Lean/CFSG.log)

The [verification page](https://xuda-ye-math.github.io/Graph-Isomorphism/verification.html) explains the computation model, the independent bit count and the group models. The [verification guide](Lean/README.md) describes how to reproduce both checks and identifies the precompiled Mathlib and AxiomMath inputs.

Questions and corrections are welcome at [ye481@purdue.edu](mailto:ye481@purdue.edu) (Xuda Ye).

## 中文

以最大度数为参数，图同构问题是**固定参数可解的（FPT）**。

[**定理 1**](Paper/main.pdf#page=13)　设两个简单无向图各有 $n$ 个顶点，且最大度数均不超过 $d$。本文的确定性算法判定两图是否同构，并在同构时给出一个同构映射。无论结果如何，算法都为每个图输出**完整自同构群的一个生成集**。

当 $n\ge 2$ 且 $d\ge 1$ 时，最坏情形下的比特操作次数满足

$$
T(n,d) \le d^{O(\log d)}n^{O(1)}.
$$

只需输入两个图，无需给出 $d$。$n$ 的指数与 $d$ 无关。只要 $d\le 2^{O(\sqrt{\log n})}$，算法就能在[多项式时间](Paper/main.pdf#page=15)内完成。算法也适用于非连通图。

若 $\sigma$ 是从 $G$ 到 $H$ 的一个同构映射，则按从左到右复合映射的约定，从 $G$ 到 $H$ 的所有同构映射恰好组成陪集 $\mathrm{Aut}(G)\sigma$。

### 近期进展

**2026 年 12 月 22 日 · 量子 FPT**　[Arunachalam、Dutt 和 Schatzki](https://arxiv.org/abs/2612.37693v1) 给出了有界错误的量子判定算法，时间界同为 $d^{O(\log d)}n^{O(1)}$。受其[第 5 节](https://arxiv.org/pdf/2612.37693v1#page=26)启发，我们简化了经典证明。每当比较排除了部分候选，只需找到一个包含所有可行解的真子群陪集，就可以在原分块上继续比较。

**2026 年 12 月 23 日 · 一般图同构**　[Hajiaghayi 和 JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.pdf) 将一般图的确定性时间上界改进为 $n^{O(\log n/(\log\log n)^{1/6})}=n^{o(\log n)}$。该界改善了对顶点数 $n$ 的依赖，本身并不推出以最大度数 $d$ 为参数的 FPT。他们在[附录 Z](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.tex#L32353-L32390) 中结合本文定理 1，进一步给出了依赖于度数的判定上界。

### 阅读路线

[论文](Paper/main.pdf)共 320 页，分为六部分、24 章，另有两个附录。可以先看 [Petersen 图的两种画法](Paper/main.pdf#page=14)，再看算法如何用 [387 个比特](Paper/main.pdf#page=290)表示全部 120 个同构映射。下表采用正文印刷页码。

| 阅读起点 | 主要内容 |
| --- | --- |
| [第 1 章](Paper/chapters/01-introduction.tex)，第 1–8 页 | [定理 1](Paper/main.pdf#page=13)给出完整输出和比特复杂度。[表 1.2](Paper/main.pdf#page=16)比较各项时间上界。 |
| [第 3 章](Paper/chapters/03-graph-reduction.tex)，第 18–34 页 | 如何用至多 $4n^2$ 次字符串稳定子计算比较连通分支，并恢复两个自同构群。 |
| [第 8–11 章](Paper/main.pdf#page=138)，第 127–148 页 | 从根延拓映射，或在模去公共平移后比较逐行修正量，以此找出一个限制条件。[引理 11.6](Paper/main.pdf#page=156)给出直和分解，或构造一个作用核可控的小规模置换作用。 |
| [第 12 章](Paper/chapters/12-intersection.tex)，第 149–155 页 | [在 $\sqrt{s}$ 处停止切分](Paper/main.pdf#page=162)，再[按父块对终端块分组](Paper/main.pdf#page=163)，控制递归处理的点数。[定理 12.10](Paper/main.pdf#page=166)把局部开销转化为图同构的时间界。[定理 12.11](Paper/main.pdf#page=166)给出第一个参数因子 $2^{O(d\log(d+2))}$。 |
| [第 16 章](Paper/chapters/16-radical-lifting.tex)，第 208–216 页 | [定理 16.14](Paper/main.pdf#page=227)通过比较子空间，将参数因子降至 $2^{O(d)}$。 |
| [第六部分](Paper/main.pdf#page=228)，第 17–24 章，第 217–280 页 | 细分坐标并更换作用群，将参数因子降至 $d^{O(\log d)}$。第 278 页完成[定理 1 的证明](Paper/main.pdf#page=289)。 |

最后一步使用了 Hajiaghayi 和 JafariRaviz 在[预印本第 2 版命题 7.2](https://arxiv.org/pdf/2611.01399v2#page=24)中给出的字符串同构算法。本文的[命题 4.15](Paper/main.pdf#page=56)列出调用该算法时所需的输入与输出。

[证明提纲](Pseudo-Proofs/README.md#reading-order)共十二章、70 个编号文件，另附参考文献。可以从[图同构主定理](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main)出发，也可以用[离线阅读器](Pseudo-Proofs/dependencies.html?lang=zh)检索 425 个数学条目和 35 条文献，查看每个条目的前置条件、使用它的结论和对应的论文页码。在本地使用 PDF 跳转时，请保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列。

### Lean 形式化验证

[定理 1](Paper/main.pdf#page=13) 的 Lean 4 验证分为两部分。

1. **使用 `GI.CFSG` 证明图同构定理。** [图同构证明](Lean/Integration/LogSquared/Main.lean#L30-L43)验证了任意两张同阶图在合法邻接表编码下的运行时间上界和全部输出。[GI.log](Lean/GI.log)
2. **从 AxiomMath 的分类定理推出 `GI.CFSG`。** [Equivalence 模块](Lean/Equivalence/Classification.lean#L19-L24)从 [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) 的定理推导出第一部分所需的分类前提，代入后得到[最终定理](Lean/Equivalence/Main.lean#L25-L34)。[CFSG.log](Lean/CFSG.log)

[验证页面](https://xuda-ye-math.github.io/Graph-Isomorphism/verification-zh.html)说明了计算模型、独立的比特开销复算及各族群模型的对应关系。[验证指南](Lean/README.md)列出了两次复验的步骤和使用的 Mathlib 与 AxiomMath 预编译输入。

如果您对本项目感兴趣或有修正建议，请联系 Xuda Ye（[ye481@purdue.edu](mailto:ye481@purdue.edu)）。
