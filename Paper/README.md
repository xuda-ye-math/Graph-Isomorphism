# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin** · Purdue University

[Manuscript (PDF)](main.pdf) · [LaTeX source](main.tex) · [Proof outline](../Pseudo-Proofs/README.md) · [Interactive proof](../Pseudo-Proofs/dependencies.html) · [Project overview](../README.md)

[Theorem 1](main.pdf#page=13) gives a deterministic algorithm for two simple undirected graphs on $n$ vertices of maximum degree at most $d$. It decides isomorphism and returns generators of **both full automorphism groups**, even when the graphs are nonisomorphic. On a positive instance it also returns one isomorphism. Composing it with the symmetries of either graph gives every isomorphism between the two.

For $n\ge 2$ and $d\ge 1$ the bit cost is $d^{O(\log d)}n^{O(1)}$. The [input and output conventions](main.pdf#page=20) cover the empty graph and include the cost of writing the generators. The degree bound need not be supplied to the algorithm.

## Three bounds with the same output

[Table 1.1](main.pdf#page=14) follows one local comparison through three versions of the algorithm. [Proposition 3.17](main.pdf#page=42) reduces the graph problem to at most $4n^2$ string stabilizations. [Theorem 12.10](main.pdf#page=202) shows how the local cost enters the total running time while the exponent of $n+2$ stays independent of $d$.

| Local calculation | Bit operations | Proof |
| --- | --- | --- |
| Enumerate a batch | $2^{O(d\log(d+2))}(n+2)^{O(1)}$ | [Theorem 12.11, p. 192](main.pdf#page=203) |
| Compare spans up to a unit | $2^{O(d)}(n+2)^{O(1)}$ | [Theorem 16.14, p. 254](main.pdf#page=265) |
| Refine coordinates and change groups | $2^{O(\log^2(d+2))}(n+2)^{O(1)}$ | [Theorem 1, p. 317](main.pdf#page=328) |

The last row uses the string isomorphism algorithm of Hajiaghayi and JafariRaviz, [preprint v2, Proposition 7.2](https://arxiv.org/pdf/2611.01399v2#page=24). [Proposition 4.15](main.pdf#page=55) states the input and output used here. [Appendix C](main.pdf#page=340) lists the external results and where they enter the proof.

## Reading guide

Start by covering the last row of [Figure 1.1](main.pdf#page=12). How many of the six permutations of the first neighborhood survive when the last row is visible? [Section 3.5](main.pdf#page=40) explains how to keep all the surviving maps, even when a graph has several identical components. For a complete example, compare the [two drawings of the Petersen graph](main.pdf#page=14) with the [387-bit reply](main.pdf#page=329) encoding all 120 matches. [Section 24.8](main.pdf#page=329) asks what remains to obtain a polynomial bound for unrestricted graphs.

The 361-page PDF opens with the title page and abstract, a [preface](main.pdf#page=2) and the [contents](main.pdf#page=4). The table uses printed page numbers. Printed page 1 is PDF page 12.

| Part | Chapters and source files | Pages |
| --- | --- | ---: |
| [I · The graph problem](main.pdf#page=12) | [1. Graph isomorphism and the degree parameter](chapters/01-introduction.tex) · [2. Computation and fixed-parameter tractability](chapters/02-computation.tex) · [3. From neighborhoods to permutation groups](chapters/03-graph-reduction.tex) | 1–33 |
| [II · Groups, algebras and tables](main.pdf#page=45) | [4. Finite simple groups and effective quotients](chapters/04-finite-groups.tex) · [5. Finite fields, algebras and modules](chapters/05-algebras.tex) · [6. Compatible tables and local actions](chapters/06-tables.tex) | 34–100 |
| [III · The structure of an intersection](main.pdf#page=112) | [7. Vector transport from permutation actions](chapters/07-vector-transport.tex) · [8. A height for finite groups](chapters/08-height.tex) · [9. Nonabelian layers and linked projections](chapters/09-nonabelian-layers.tex) · [10. The abelian discrepancy](chapters/10-abelian-layers.tex) | 101–173 |
| [IV · A uniform polynomial exponent](main.pdf#page=185) | [11. Counting one structural reduction](chapters/11-task-count.tex) · [12. Smaller faithful actions and the FPT theorem](chapters/12-intersection.tex) | 174–192 |
| [V · Single-exponential transport](main.pdf#page=204) | [13. Restricting a permutation group on a fixed set](chapters/13-restrictions.tex) · [14. Projective actions and two commuting algebras](chapters/14-projective-actions.tex) · [15. Paths and simultaneous changes of coordinates](chapters/15-synchronization.tex) · [16. Radical lifting and the single-exponential bound](chapters/16-radical-lifting.tex) | 193–254 |
| [VI · Quasipolynomial dependence on the degree](main.pdf#page=266) | [17. The cost of simultaneous simple quotients](chapters/17-simple-factors.tex) · [18. What a short list of vectors detects](chapters/18-movement.tex) · [19. Cyclic spaces under a change of group](chapters/19-cyclic-spaces.tex) · [20. Comparing a batch of named positions](chapters/20-batches.tex) · [21. Small simple sections](chapters/21-small-sections.tex) · [22. Two representations of the same group](chapters/22-two-representations.tex) · [23. Rational coordinates in different characteristics](chapters/23-rational-coordinates.tex) · [24. From local coordinates to graph isomorphism](chapters/24-degree.tex) | 255–319 |
| [Appendices](main.pdf#page=331) | [A. A second proof for alternating groups](appendices/a-alternating.tex) · [B. Further estimates for the height](appendices/b-height.tex) · [C. External theorems](appendices/c-external.tex) | 320–332 |
| [End matter](main.pdf#page=344) | [Formal verification and declaration of AI use](verification.tex) · [References](references.bib) | 333–336 |
| Indexes | [Notation](main.pdf#page=348) · [Algorithms](main.pdf#page=353) · [Subjects](main.pdf#page=359) | 337–350 |

## Formal verification

The [verification note](main.pdf#page=344) on p. 333 describes [Lean M3](../Lean-M3/README.md#verification). Assuming the [covering direction of the classification of finite simple groups](../Lean-M3/GITheory/FPT/Classification.lean#L20), [the joint theorem](../Lean-M3/Isomorphism/Enumeration/OfCFSG.lean#L60) gives one deterministic program with bit cost at most $2^{a d\lceil\log(d+2)\rceil}(n+2)^b$ for absolute constants $a,b$ and binary logarithms. This matches [Theorem 12.11](main.pdf#page=203) for deciding isomorphism and returning one isomorphism when it exists. The two sharper bounds and the construction of generating sets for both full automorphism groups remain outside this formalization.

## Building the paper

From this directory, with a TeX distribution including pdfLaTeX, BibTeX, TikZ and `latexmk`, run

```sh
latexmk -pdf -synctex=1 -interaction=nonstopmode -halt-on-error main.tex
```

The default settings in [main.tex](main.tex) build the complete paper. For a shorter reading copy, work in a copy of this directory and change one switch from `false` to `true`. Use `\outlinetrue` for the compact contents, `\partonetrue` through `\partfivetrue` to stop after a chosen part, or `\partialcopytrue` for all six parts without the appendices and indexes.

All figures are drawn in TikZ. The three indexes are [LaTeX source files](indexes). The build date comes from the system clock. The paper builds independently of the rest of the repository. Comments beginning with `% PP` give exact paths into the separately numbered proof outline.
