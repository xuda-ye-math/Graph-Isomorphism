# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye · Deming Chu · Guang Lin** · Purdue University

[Project page](https://xuda-ye-math.github.io/Graph-Isomorphism/) · [Chinese site](https://xuda-ye-math.github.io/Graph-Isomorphism/index-zh.html) · [English overview](#english) · [Chinese overview](#中文) · [Recent results](#recent-results)

[Paper (PDF)](Paper/main.pdf) · [Poster (PDF)](Poster/poster.pdf) · [LaTeX source](Paper/main.tex) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Proof reader](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html) · [Dependency graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html?graph=1)

[Lean M5](Lean-M5/README.md) · [Joint theorem](Lean-M5/Integration/LogSquared/Main.lean#L30) · [Lean dependency graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M5/dependencies.html#proof/Main) · [Verification](Lean-M5/README.md#verification) · [Logs](Lean-M5/Logs/M5-README.md) · [Milestones](#lean-milestones)

**Related project** · [Graph Isomorphism with an Excluded Topological Minor](https://github.com/xuda-ye-math/Graph-Isomorphism-Exclude) · [English site](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/) · [中文主页](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/index-zh.html)

## English

Graph isomorphism is **fixed-parameter tractable in the maximum degree**.

[**Theorem 1**](Paper/main.pdf#page=13). Suppose two simple undirected graphs each have $n$ vertices and maximum degree at most $d$. Our deterministic algorithm decides whether the graphs are isomorphic and returns one isomorphism if they are. In either case, it returns **a generating set for each graph’s full automorphism group**.

For $n\ge 2$ and $d\ge 1$, the worst-case number of bit operations satisfies

$$
T(n,d) \le d^{O(\log d)}\,n^{O(1)}.
$$

The two graphs are the only inputs. The exponent of $n$ is independent of $d$, so $d\le 2^{O(\sqrt{\log n})}$ suffices for [polynomial time](Paper/main.pdf#page=15). The algorithm also works for disconnected graphs.

If $\sigma$ is an isomorphism from $G$ to $H$, all such isomorphisms form the coset $\mathrm{Aut}(G)\sigma$ when maps are composed from left to right.

### Recent results

**22 December 2026 · Quantum FPT.** [Arunachalam, Dutt and Schatzki](https://arxiv.org/abs/2612.37693v1) give a bounded-error quantum decision algorithm with the same $d^{O(\log d)}n^{O(1)}$ dependence as our classical bound. Their [Section 5](https://arxiv.org/pdf/2612.37693v1#page=26) suggested a way to simplify our proof. A failed comparison can yield one restriction on the candidates. We keep all matches in a smaller coset and repeat on the same partition.

**23 December 2026 · Unrestricted graphs.** [Hajiaghayi and JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.pdf) give a deterministic $n^{O(\log n/(\log\log n)^{1/6})}=n^{o(\log n)}$ bound. This improves the dependence on $n$ for general graphs. It does not by itself give fixed-parameter tractability in $d$. Their [Appendix Z](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.tex#L32353-L32390) combines the unrestricted result with our Theorem 1 for a degree-sensitive decision bound.

**24 December 2026 · Lean M5.** Under the classification of finite simple groups, [M5](#lean-milestones) verifies the bound and all outputs of Theorem 1. The [timeline on p. 292](Paper/main.pdf#page=303) traces the first manuscript on 14 December, the stronger theorem on 16 December and the [simplified proof](Paper/PLAN.md) of 23 December.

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

### Lean milestones

All five milestones are complete under one explicit hypothesis, [`GI.CFSG`](Lean-M5/GITheory/FPT/Classification.lean#L20). It states that every finite simple group is isomorphic to a group on the specified list. Each milestone gives a single deterministic program that decides isomorphism for all valid inputs and returns a vertex bijection whenever the graphs are isomorphic.

| Milestone | Completed | Verified statement |
| --- | --- | --- |
| [M1 · Uniform FPT](Lean-M1/README.md) | [2026-12-15](Lean-M1/Logs/M1-Summary.log) | [`GI.fpt_of_cfsg`](Lean-M1/Isomorphism/FPT.lean#L18) gives $f(d)(n+2)^c$ for a positive computable function $f$ and an absolute constant $c$. |
| [M2 · Explicit degree dependence](Lean-M2/README.md) | [2026-12-16](Lean-M2/Verification/M2/Evidence/ProofRun.log) | [`GI.quartic_joint_of_cfsg`](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) gives $2^{a d^4}(n+2)^b$ with the same program and absolute constants $a,b$ for the graph specification and the bit RAM interpreter. |
| [M3 · Enumeration bound](Lean-M3/README.md) | [2026-12-17](Lean-M3/Logs/README.md) | [`GI.enumeration_joint_of_cfsg`](Lean-M3/Isomorphism/Enumeration/OfCFSG.lean#L60) gives $2^{a d\lceil\log(d+2)\rceil}(n+2)^b$ with a binary logarithm and absolute constants $a,b$. The bound includes input, execution and output. |
| [M4 · Single-exponential bound](Lean-M4/README.md) | [2026-12-19](Lean-M4/Logs/README.md) | [`GI.single_exponential_joint_of_cfsg`](Lean-M4/Isomorphism/SingleExponential/OfCFSG.lean#L61) gives $T(n,d)\le 2^{a d}(n+2)^b$. The same program and absolute constants $a,b$ work for any common degree bound and for the actual maximum degree. |
| [M5 · Quasipolynomial dependence on degree](Lean-M5/README.md) | [2026-12-24](Lean-M5/Logs/M5-Summary.json) | [`GI.log_squared_full_joint_of_cfsg`](Lean-M5/Integration/LogSquared/Main.lean#L30) gives $T(n,d)\le 2^{a\lceil\log(d+2)\rceil^2}(n+2)^b$ and a generating set for each full automorphism group on every input. |

**M5 verifies [Theorem 1](Paper/main.pdf#page=13) under the classification hypothesis.** For $n\ge 2$ and $d\ge 1$ the bound is $d^{O(\log d)}n^{O(1)}$. Even when the graphs are nonisomorphic, the [output](Lean-M5/Verification/M5Contract.lean) contains both generating sets. A [second interpreter](Lean-M5/Verification/RECOUNT.md) checks the cost of the same program, including memory addresses and the complete input and output.

The [verification record](Lean-M5/Logs/M5-README.md) covers 18,116 modules in the joint build and a separate kernel replay of the upstream string solver. The [verification guide](Lean-M5/README.md#verification) distinguishes checking the archived evidence from running Lean. The proof uses a different recursion and recovers automorphisms through stabilizer chains. See the [comparison with the paper](Lean-M5/README.md#comparison-with-the-paper).

Some links in the M2 and M3 diagrams refer to the [earlier proof outline](https://github.com/xuda-ye-math/Graph-Isomorphism/tree/e7fc1aa5eb2e1f59f4165cc1ca47feee7c6e3ccc/Pseudo-Proofs). To trace a replaced file, search for its original path in the [reader](Pseudo-Proofs/dependencies.html). The [M4 outline](Lean-M4/Pseudo-Proofs/README.md) and [M5 outline](Lean-M5/Pseudo-Proofs/README.md) accompany their respective Lean sources.

Questions and corrections are welcome at [ye481@purdue.edu](mailto:ye481@purdue.edu) (Xuda Ye).

## 中文

以最大度数为参数，图同构问题是**固定参数可解的（FPT）**。

[**定理 1**](Paper/main.pdf#page=13)　设两个简单无向图各有 $n$ 个顶点，且最大度数均不超过 $d$。本文的确定性算法判定两图是否同构，并在同构时给出一个同构映射。无论结果如何，算法都为每个图输出**完整自同构群的一个生成集**。

当 $n\ge 2$ 且 $d\ge 1$ 时，最坏情形下的比特操作次数满足

$$
T(n,d) \le d^{O(\log d)}\,n^{O(1)}.
$$

只需输入两个图，无需给出 $d$。$n$ 的指数与 $d$ 无关。只要 $d\le 2^{O(\sqrt{\log n})}$，算法就能在[多项式时间](Paper/main.pdf#page=15)内完成。算法也适用于非连通图。

若 $\sigma$ 是从 $G$ 到 $H$ 的一个同构映射，则按从左到右复合映射的约定，从 $G$ 到 $H$ 的所有同构映射恰好组成陪集 $\mathrm{Aut}(G)\sigma$。

### 近期进展

**2026 年 12 月 22 日 · 量子 FPT**　[Arunachalam、Dutt 和 Schatzki](https://arxiv.org/abs/2612.37693v1) 给出了有界错误的量子判定算法，时间界同为 $d^{O(\log d)}n^{O(1)}$。受其[第 5 节](https://arxiv.org/pdf/2612.37693v1#page=26)启发，我们简化了经典证明。每当比较排除了部分候选，只需找到一个包含所有可行解的真子群陪集，就可以在原分块上继续比较。

**2026 年 12 月 23 日 · 一般图同构**　[Hajiaghayi 和 JafariRaviz](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.pdf) 将一般图的确定性时间上界改进为 $n^{O(\log n/(\log\log n)^{1/6})}=n^{o(\log n)}$。该界改善了对顶点数 $n$ 的依赖，本身并不推出以最大度数 $d$ 为参数的 FPT。他们在[附录 Z](https://github.com/mahdi-jfri/GraphIsomorphismSubLog2/blob/92320d89e929aa13325a055c362724855e1d1521/paper/paper.tex#L32353-L32390) 中结合本文定理 1，进一步给出了依赖于度数的判定上界。

**2026 年 12 月 24 日 · Lean M5**　在有限单群分类定理的前提下，[M5](#lean-形式化里程碑) 已验证定理 1 的时间界和全部输出要求。论文[第 292 页的时间线](Paper/main.pdf#page=303)记录了 12 月 14 日的首稿、16 日给出的更强结论和 23 日的[证明简化](Paper/PLAN.md)。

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

### Lean 形式化里程碑

五个里程碑均已完成，唯一的显式数学前提是 [`GI.CFSG`](Lean-M5/GITheory/FPT/Classification.lean#L20)，即每个有限单群都同构于指定清单中的某个群。每个里程碑都给出一个适用于所有合法输入的确定性程序，判定两图是否同构，并在同构时返回一个同构映射。

| 里程碑 | 完成日期 | 已验证的结论 |
| --- | --- | --- |
| [M1 · 统一的 FPT 界](Lean-M1/README.md) | [2026-12-15](Lean-M1/Logs/M1-Summary.log) | [`GI.fpt_of_cfsg`](Lean-M1/Isomorphism/FPT.lean#L18) 给出时间界 $f(d)(n+2)^c$，其中 $f$ 是正值可计算函数，$c$ 是绝对常数。 |
| [M2 · 显式的度数依赖](Lean-M2/README.md) | [2026-12-16](Lean-M2/Verification/M2/Evidence/ProofRun.log) | [`GI.quartic_joint_of_cfsg`](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) 给出时间界 $2^{a d^4}(n+2)^b$。图问题的规格与比特 RAM 解释器的实际运行使用同一程序和同一组绝对常数 $a,b$。 |
| [M3 · 枚举界](Lean-M3/README.md) | [2026-12-17](Lean-M3/Logs/README.md) | [`GI.enumeration_joint_of_cfsg`](Lean-M3/Isomorphism/Enumeration/OfCFSG.lean#L60) 给出时间界 $2^{a d\lceil\log(d+2)\rceil}(n+2)^b$，其中对数以 2 为底，$a,b$ 为绝对常数。该界计入读取输入、执行计算和写出答案的全部开销。 |
| [M4 · 单指数界](Lean-M4/README.md) | [2026-12-19](Lean-M4/Logs/README.md) | [`GI.single_exponential_joint_of_cfsg`](Lean-M4/Isomorphism/SingleExponential/OfCFSG.lean#L61) 给出时间界 $T(n,d)\le 2^{a d}(n+2)^b$。对任意公共度数上界和实际最大度数，同一程序和同一组绝对常数 $a,b$ 均适用。 |
| [M5 · 度数上的拟多项式界](Lean-M5/README.md) | [2026-12-24](Lean-M5/Logs/M5-Summary.json) | [`GI.log_squared_full_joint_of_cfsg`](Lean-M5/Integration/LogSquared/Main.lean#L30) 给出 $T(n,d)\le 2^{a\lceil\log(d+2)\rceil^2}(n+2)^b$，并在所有合法输入上分别给出两个完整自同构群的生成集。 |

**在上述分类假设下，M5 已验证[定理 1](Paper/main.pdf#page=13) 的完整结论。** 当 $n\ge 2$ 且 $d\ge 1$ 时，时间界为 $d^{O(\log d)}n^{O(1)}$。即使两图不同构，[输出](Lean-M5/Verification/M5Contract.lean)中仍包含两个生成集。[第二个解释器](Lean-M5/Verification/RECOUNT.md)独立复核同一程序的比特开销，计入访存地址和完整的输入输出。

[验证记录](Lean-M5/Logs/M5-README.md)覆盖联合构建的 18,116 个模块，并包含对上游串同构程序的单独内核重放。[验证指南](Lean-M5/README.md#verification)分别说明如何核对归档记录和实际运行 Lean。形式化证明采用了不同的递归切分，并通过稳定子链恢复自同构群，详见[与论文的对照](Lean-M5/README.md#comparison-with-the-paper)。

M2 和 M3 依赖图中的部分链接指向[旧版证明提纲](https://github.com/xuda-ye-math/Graph-Isomorphism/tree/e7fc1aa5eb2e1f59f4165cc1ca47feee7c6e3ccc/Pseudo-Proofs)。如文件已被替换，可在[阅读页](Pseudo-Proofs/dependencies.html?lang=zh)搜索原路径。[M4](Lean-M4/Pseudo-Proofs/README.md) 和 [M5](Lean-M5/Pseudo-Proofs/README.md) 的证明提纲分别随对应的 Lean 源码归档。

如果您对本项目感兴趣或有修正建议，请联系 Xuda Ye（[ye481@purdue.edu](mailto:ye481@purdue.edu)）。
