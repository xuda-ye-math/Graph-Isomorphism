# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin** · Purdue University

[Manuscript (PDF)](main.pdf) · [LaTeX source](main.tex) · [Proof outline](../Pseudo-Proofs/README.md) · [Interactive proof](../Pseudo-Proofs/dependencies.html) · [Project overview](../README.md)

[Theorem 1](main.pdf#page=13) gives a deterministic algorithm for two simple undirected graphs on $n$ vertices of maximum degree at most $d$. It decides isomorphism and returns a generating set for **each full automorphism group**, even when the graphs are nonisomorphic. On a positive instance it also returns one isomorphism. Composing it with the symmetries of either graph gives every isomorphism between the two.

For $n\ge 2$ and $d\ge 1$ the bit cost is $d^{O(\log d)}n^{O(1)}$. The [input and output conventions](main.pdf#page=21) cover the empty graph and include the cost of writing the generators. The degree bound need not be supplied to the algorithm.

## Three bounds with the same output

[Table 1.1](main.pdf#page=14) follows one local comparison through three versions of the algorithm. [Proposition 3.17](main.pdf#page=43) reduces the graph problem to at most $4n^2$ string stabilizations. [Theorem 12.10](main.pdf#page=166) shows how the local cost enters the total running time while the exponent of $n+2$ stays independent of $d$.

| Local calculation | Bit operations | Proof |
| --- | --- | --- |
| Enumerate a batch | $2^{O(d\log(d+2))}(n+2)^{O(1)}$ | [Theorem 12.11, p. 155](main.pdf#page=166) |
| Compare spans up to a unit | $2^{O(d)}(n+2)^{O(1)}$ | [Theorem 16.14, p. 216](main.pdf#page=227) |
| Refine coordinates and change groups | $2^{O(\log^2(d+2))}(n+2)^{O(1)}$ | [Theorem 1, p. 278](main.pdf#page=289) |

The last row uses the string isomorphism algorithm of Hajiaghayi and JafariRaviz, [preprint v2, Proposition 7.2](https://arxiv.org/pdf/2611.01399v2#page=24). [Proposition 4.15](main.pdf#page=56) states the input and output used here. [Appendix B](main.pdf#page=297) lists the external results and where they enter the proof.

## How the intersection is computed

Suppose some pairs fail a comparison of two lists. Unless we can reject all pairs at once, it suffices to find a proper coset containing every match. [Chapter 8](main.pdf#page=138) restarts the comparison in this smaller coset, on the same blocks. [Chapter 9](main.pdf#page=142) extends one map from each root when the corrections are linked by nonabelian factors. [Chapter 10](main.pdf#page=149) compares independent changes of the rows modulo the changes a single translation can make.

After the [cut at $\sqrt{s}$](main.pdf#page=162), there may still be $s$ terminal blocks. Those arising from a split have at most $\sqrt{s}$ distinct parents. A [second localization](main.pdf#page=163) groups the labels by parent and handles the action on each family locally. Applying the degree bound once to the requests of [Proposition 12.4](main.pdf#page=161) gives [linear dependence on logarithmic order](main.pdf#page=164). All three running times use the same recursion test.

For applications to other problems, [Corollary 24.12](main.pdf#page=288) gives transport in explicit actions of permutation quotients. For a nonempty answer it returns a lift of a representative and a generating set for the full preimage of the answer subgroup. [Lemma 10.3](main.pdf#page=150) and [Lemma 12.2](main.pdf#page=160) give the permutation sources for the two affine calculations. The [timeline and availability statement](main.pdf#page=303) distinguish the successive versions and credit the work that led to this proof.

## Reading guide

Start by covering the last row of [Figure 1.1](main.pdf#page=12). How many of the six permutations of the first neighborhood survive when the last row is visible? [Section 3.5](main.pdf#page=41) explains how to keep all the surviving maps, even when a graph has several identical components. For a complete example, compare the [two drawings of the Petersen graph](main.pdf#page=14) with the [387-bit reply](main.pdf#page=290) encoding all 120 matches. [Section 24.8](main.pdf#page=290) asks what remains to obtain a polynomial bound for unrestricted graphs.

The 320-page PDF opens with the title page and abstract, a [preface](main.pdf#page=2) and the [contents](main.pdf#page=4). The table uses printed page numbers. Printed page 1 is PDF page 12.

| Part | Chapters and source files | Pages |
| --- | --- | ---: |
| [I · The graph problem](main.pdf#page=12) | [1. Graph isomorphism and the degree parameter](chapters/01-introduction.tex) · [2. Computation and fixed-parameter tractability](chapters/02-computation.tex) · [3. From neighborhoods to permutation groups](chapters/03-graph-reduction.tex) | 1–34 |
| [II · Groups, algebras and tables](main.pdf#page=46) | [4. Finite simple groups and effective quotients](chapters/04-finite-groups.tex) · [5. Finite fields, algebras and modules](chapters/05-algebras.tex) · [6. Compatible tables and local actions](chapters/06-tables.tex) | 35–101 |
| [III · The structure of an intersection](main.pdf#page=113) | [7. Vector transport from permutation actions](chapters/07-vector-transport.tex) · [8. One restriction at a time](chapters/08-block-comparisons.tex) · [9. Links between nonabelian factors](chapters/09-root-maps.tex) · [10. A common translation](chapters/10-common-translation.tex) | 102–141 |
| [IV · A uniform polynomial exponent](main.pdf#page=153) | [11. Local comparisons and faithful actions](chapters/11-faithful-images.tex) · [12. A square-root cut and the FPT theorem](chapters/12-intersection.tex) | 142–155 |
| [V · Single-exponential transport](main.pdf#page=167) | [13. Restricting a permutation group on a fixed set](chapters/13-restrictions.tex) · [14. Projective actions and two commuting algebras](chapters/14-projective-actions.tex) · [15. Paths and simultaneous changes of coordinates](chapters/15-synchronization.tex) · [16. Radical lifting and the single-exponential bound](chapters/16-radical-lifting.tex) | 156–216 |
| [VI · Quasipolynomial dependence on the degree](main.pdf#page=228) | [17. The cost of simultaneous simple quotients](chapters/17-simple-factors.tex) · [18. What a short list of vectors detects](chapters/18-movement.tex) · [19. Cyclic spaces under a change of group](chapters/19-cyclic-spaces.tex) · [20. Comparing a batch of named positions](chapters/20-batches.tex) · [21. Small simple sections](chapters/21-small-sections.tex) · [22. Two representations of the same group](chapters/22-two-representations.tex) · [23. Rational coordinates in different characteristics](chapters/23-rational-coordinates.tex) · [24. From local coordinates to graph isomorphism](chapters/24-degree.tex) | 217–280 |
| [Appendices](main.pdf#page=292) | [A. A second proof for alternating groups](appendices/a-alternating.tex) · [B. External theorems](appendices/b-external.tex) | 281–290 |
| [End matter](main.pdf#page=302) | [Formal verification](verification.tex) · [Timeline, data, code and declaration of AI use](main.pdf#page=303) · [References](references.bib) | 291–295 |
| Indexes | [Notation](main.pdf#page=307) · [Algorithms](main.pdf#page=312) · [Subjects](main.pdf#page=318) | 296–309 |

## Formal verification

The [Lean 4 formalization](../Lean/README.md) of [Theorem 1](main.pdf#page=13) is complete under the [covering direction of the classification of finite simple groups](../Lean/GITheory/FPT/Classification.lean#L24). The [joint theorem](../Lean/Integration/LogSquared/Main.lean#L30) proves $T(n,d)\le 2^{a\lceil\log(d+2)\rceil^2}(n+2)^b$ for one deterministic program. It returns both generating sets on every valid input and an isomorphism whenever one exists.

The [verification note](main.pdf#page=302) on p. 291 compares the two proofs. The [computation model and theorem interfaces](https://xuda-ye-math.github.io/Graph-Isomorphism/verification.html) give the precise bit charges and output specification. The [global audit](../Lean/Verification/GlobalAudit.lean) checks the expanded statement, a second count of the same execution and the axioms of the exported theorems. The [graph build](../Lean/GI.log) keeps the classification input explicit. A [separate Lean module](../Lean/Equivalence/Classification.lean#L19-L24) derives it from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) and [applies it to the graph theorem](../Lean/Equivalence/Main.lean#L25-L34). See the [supplemental log](../Lean/CFSG.log) and the paper’s [timeline](main.pdf#page=303) on p. 292.

## Building the paper

From this directory, with a TeX distribution including pdfLaTeX, BibTeX, TikZ and `latexmk`, run

```sh
latexmk -pdf -synctex=1 -interaction=nonstopmode -halt-on-error main.tex
```

The default settings in [main.tex](main.tex) build the complete paper. For a shorter reading copy, work in a copy of this directory and change one switch from `false` to `true`. Use `\outlinetrue` for the compact contents, `\partonetrue` through `\partfivetrue` to stop after a chosen part, or `\partialcopytrue` for all six parts without the appendices and indexes.

All figures are drawn in TikZ. The three indexes are [LaTeX source files](indexes). The build date comes from the system clock. The paper builds independently of the rest of the repository. Comments beginning with `% PP` give exact paths into the separately numbered proof outline.
