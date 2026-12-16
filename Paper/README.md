# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin** · Purdue University

[Manuscript (PDF)](main.pdf) · [LaTeX entry point](main.tex) · [Proof outline](../Pseudo-Proofs/README.md) · [Interactive proof](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html) · [Project overview](../README.md)

Theorem 1 on p. 2 gives a deterministic isomorphism test that returns a vertex bijection on positive instances. Its proof on p. 233 combines two results. Theorem 3 on p. 170 explains how the time for a local subspace problem enters the graph bound. Proposition 16.10 on p. 231 solves that problem in single-exponential time in the number of permutation letters. For fixed-parameter tractability alone, the elementary search already suffices at the end of Part IV.

## Reading guide

The 269-page PDF opens with a title page, a [preface](preface.tex) and a table of contents. The page ranges below use the printed numbering. Page 1 of the main text is the tenth page of the PDF.

| Part | Chapters and source files | Pages |
| --- | --- | ---: |
| I · The graph problem | [1. Graph isomorphism and the degree parameter](chapters/01-introduction.tex) · [2. Computation and fixed-parameter tractability](chapters/02-computation.tex) · [3. From neighborhoods to permutation groups](chapters/03-graph-reduction.tex) | 1–31 |
| II · Groups, algebras and tables | [4. Finite simple groups and effective quotients](chapters/04-finite-groups.tex) · [5. Finite fields, algebras and modules](chapters/05-algebras.tex) · [6. Compatible tables and local actions](chapters/06-tables.tex) | 32–87 |
| III · The structure of an intersection | [7. Vector transport from permutation actions](chapters/07-vector-transport.tex) · [8. A height for finite groups](chapters/08-height.tex) · [9. Nonabelian layers and linked projections](chapters/09-nonabelian-layers.tex) · [10. The abelian discrepancy](chapters/10-abelian-layers.tex) | 88–154 |
| IV · A uniform polynomial exponent | [11. Counting one structural reduction](chapters/11-task-count.tex) · [12. Smaller faithful actions and the FPT theorem](chapters/12-intersection.tex) | 155–171 |
| V · Single-exponential transport | [13. Restricting a permutation group on a fixed set](chapters/13-restrictions.tex) · [14. Projective actions and two commuting algebras](chapters/14-projective-actions.tex) · [15. Paths and simultaneous changes of coordinates](chapters/15-synchronization.tex) · [16. Radical lifting and the single-exponential bound](chapters/16-radical-lifting.tex) | 172–234 |
| Appendices | [A. A second proof for alternating groups](appendices/a-alternating.tex) · [B. Further estimates for the height](appendices/b-height.tex) · [C. External theorems](appendices/c-external.tex) | 235–246 |
| End matter | [Formal verification and declaration of AI use](verification.tex) · [References](references.bib) | 247–250 |
| Indexes | [Notation](indexes/notation.tex) · [Algorithms](indexes/algorithms.tex) · [Subjects](indexes/subject.tex) | 251–260 |

The [formal verification note](verification.tex) on p. 247 describes [Lean M2](../Lean-M2/README.md#verification). Assuming the [covering direction of the classification of finite simple groups](../Lean-M2/GITheory/FPT/Classification.lean#L20), [the joint theorem](../Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) gives one program and absolute constants $a,b$ with total cost at most $2^{a d^4}(n+2)^b$. Formalizing the stronger single-exponential bound of Theorem 1 remains open.

## Building the paper

From this directory, with a TeX distribution including pdfLaTeX, BibTeX, TikZ and `latexmk`, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The default settings in [main.tex](main.tex) build the complete paper. To keep the distributed PDF intact, run the command in a copy of this directory. The figures are drawn in TikZ and the three indexes are LaTeX source files. The build date comes from the system clock.

The article is self-contained with respect to the other directories in this repository. Comments beginning with `% PP` give exact paths into the proof outline for readers comparing the two presentations. The outline has its own chapter numbering.
