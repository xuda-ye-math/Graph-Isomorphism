# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye · Deming Chu · Guang Lin** · Purdue University

[Project page](https://xuda-ye-math.github.io/Graph-Isomorphism/) · [Chinese site](https://xuda-ye-math.github.io/Graph-Isomorphism/index-zh.html) · [English overview](#english) · [Chinese overview](#中文)

[Paper (PDF)](Paper/main.pdf) · [Poster (PDF)](Poster/poster.pdf) · [LaTeX source](Paper/main.tex) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Interactive proof](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html)

[Lean M2](Lean-M2/README.md) · [Joint theorem](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) · [Lean dependency graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M2/dependencies.html#quartic/QuarticMain) · [Verification](Lean-M2/README.md#verification) · [M1 archive](Lean-M1/README.md)

## English

Graph isomorphism is **fixed-parameter tractable (FPT)** in the maximum degree. Given two simple undirected graphs on $n$ vertices each, with maximum degree at most $d$, our deterministic algorithm decides whether they are isomorphic and returns an isomorphism whenever one exists. For $n\ge 1$ its worst-case cost in bit operations satisfies

$$
T(n,d) \le 2^{O(d)} n^{O(1)}.
$$

The algorithm reads the two graphs and measures their degrees. It also works for disconnected graphs. The exponent of $n$ is independent of $d$, so even when $d=O(\log n)$ the running time is polynomial.

### Reading the proof

The [269-page manuscript](Paper/main.pdf) has five parts, sixteen chapters and three appendices. The page numbers below are printed page numbers.

| Where to start | What to look for |
| --- | --- |
| [Chapter 1](Paper/chapters/01-introduction.tex), pp. 1–6 | Theorem 1 on p. 2, a Petersen graph example and a guide to the proof. |
| [Chapter 3](Paper/chapters/03-graph-reduction.tex), pp. 15–31 | The reduction to at most $n^2$ string stabilizations and recovery of a witness. |
| [Chapter 12](Paper/chapters/12-intersection.tex), pp. 163–171 | Theorem 3 transfers the local cost to graphs. Corollary 4 already gives FPT with a factor $2^{O(d\log(d+2))}$. |
| [Chapter 16](Paper/chapters/16-radical-lifting.tex), pp. 225–234 | Proposition 16.10 improves the subspace algorithm. The proof of Theorem 1 on p. 233 gives the single-exponential bound. |

The [proof outline](Pseudo-Proofs/README.md#reading-order) follows dependencies in twelve chapters. Its [offline reader](Pseudo-Proofs/dependencies.html) links 339 mathematical entries and 21 sources to the paper. Open it in a browser with `Paper/` and `Pseudo-Proofs/` side by side. For a shorter route, start at [the graph theorem](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main) and follow its prerequisites.

### Lean milestones

Both milestones are complete under one explicit hypothesis, [`GI.CFSG`](Lean-M2/GITheory/FPT/Classification.lean#L20). It states that every finite simple group is isomorphic to a group in the specified list. In both results, a single deterministic program works for every input and returns a vertex bijection on positive instances.

| Milestone | Completed | Verified statement |
| --- | --- | --- |
| [M1 · Uniform FPT](Lean-M1/README.md) | [2026-12-15](Lean-M1/Logs/M1-Summary.log) | [`GI.fpt_of_cfsg`](Lean-M1/Isomorphism/FPT.lean#L18) gives $f(d)(n+2)^c$ for a positive computable function $f$ and an absolute constant $c$. |
| [M2 · Explicit degree dependence](Lean-M2/README.md) | [2026-12-16](Lean-M2/Verification/M2/Evidence/ProofRun.log) | [`GI.quartic_joint_of_cfsg`](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) gives $2^{a d^4}(n+2)^b$ with the same program and absolute constants $a,b$ for the graph specification and the bit RAM interpreter. |

**The paper is not yet fully formalized in Lean.** The [M2 verification record](Lean-M2/Verification/M2/README.md) documents the conditional theorem. The classification hypothesis remains an input, and the paper’s stronger $2^{O(d)}n^{O(1)}$ bound remains to be formalized.

Questions and corrections are welcome at [ye481@purdue.edu](mailto:ye481@purdue.edu) (Xuda Ye).

## 中文

以最大度数为参数，图同构问题是**固定参数可解的（FPT）**。给定两个各有 $n$ 个顶点、最大度数均不超过 $d$ 的简单无向图，论文给出的确定性算法判定两图是否同构，并在同构时输出一个同构映射。对 $n\ge 1$，以比特操作次数计的最坏情形时间上界为

$$
T(n,d) \le 2^{O(d)} n^{O(1)}.
$$

算法只读取两个图的编码，自行计算顶点的度数，也适用于非连通图。由于 $n$ 的指数与 $d$ 无关，即使最大度数增长到 $d=O(\log n)$，同一个算法仍在多项式时间内完成计算。

### 阅读路线

[论文](Paper/main.pdf)共 269 页，分为五部分、十六章，另有三个附录。下表采用正文印刷页码。

| 阅读起点 | 主要内容 |
| --- | --- |
| [第 1 章](Paper/chapters/01-introduction.tex)，第 1–6 页 | 第 2 页的主定理、Petersen 图的同构实例和证明思路。 |
| [第 3 章](Paper/chapters/03-graph-reduction.tex)，第 15–31 页 | 如何用至多 $n^2$ 次字符串稳定子计算判定同构并恢复顶点映射。 |
| [第 12 章](Paper/chapters/12-intersection.tex)，第 163–171 页 | 定理 3 将局部算法的时间界转化为图算法的时间界。推论 4 以 $2^{O(d\log(d+2))}$ 的参数因子证明 FPT。 |
| [第 16 章](Paper/chapters/16-radical-lifting.tex)，第 225–234 页 | 命题 16.10 改进子空间算法。第 233 页的主定理证明由此得到单指数界。 |

[证明提纲](Pseudo-Proofs/README.md#reading-order)按依赖顺序独立编为十二章。[离线阅读器](Pseudo-Proofs/dependencies.html)将 339 个数学条目和 21 条文献链接到论文中的相应位置。下载仓库后，保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，在浏览器中打开阅读器即可。也可以从[图同构主定理](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main)出发，逆向查阅所需结论。

### Lean 形式化里程碑

两个里程碑均已完成，唯一的显式数学前提是 [`GI.CFSG`](Lean-M2/GITheory/FPT/Classification.lean#L20)，即每个有限单群都同构于指定清单中的某个群。两项定理各自给出一个适用于所有输入的确定性程序，在两图同构时还会输出顶点间的同构映射。

| 里程碑 | 完成日期 | 已验证的结论 |
| --- | --- | --- |
| [M1 · 统一的 FPT 界](Lean-M1/README.md) | [2026-12-15](Lean-M1/Logs/M1-Summary.log) | [`GI.fpt_of_cfsg`](Lean-M1/Isomorphism/FPT.lean#L18) 给出时间界 $f(d)(n+2)^c$，其中 $f$ 是正值可计算函数，$c$ 是绝对常数。 |
| [M2 · 显式的度数依赖](Lean-M2/README.md) | [2026-12-16](Lean-M2/Verification/M2/Evidence/ProofRun.log) | [`GI.quartic_joint_of_cfsg`](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) 给出时间界 $2^{a d^4}(n+2)^b$。图问题的规格与比特 RAM 解释器的实际运行使用同一程序和同一组绝对常数 $a,b$。 |

**论文尚未完全通过 Lean 形式化验证。** [M2 验证记录](Lean-M2/Verification/M2/README.md)给出了条件定理的核验过程。有限单群分类仍是显式前提，论文中更强的单指数界 $2^{O(d)}n^{O(1)}$ 仍有待形式化。

如果您对本项目感兴趣或有修正建议，请联系 Xuda Ye（[ye481@purdue.edu](mailto:ye481@purdue.edu)）。
