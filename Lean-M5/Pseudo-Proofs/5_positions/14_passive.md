---
namespace: 5_positions/14_passive
imports:
  - ../3_algebra/2_solvable.md
  - 9_named.md
  - 12_tree.md
  - 13_products.md
---

# The calculation for small simple sections

The smaller positions that accumulate in the main algorithm need a separate terminal calculation. Their combined order may still be too large for enumeration. We use a fixed number of changes of product. The smaller bound on the order of one position pays for a longer frame in each of these changes.

<a id="5_positions/14_passive::def::small"></a>`def::small` << [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [5_positions/12_tree::def::tree](12_tree.md#5_positions/12_tree::def::tree), [5_positions/13_products::def::change](13_products.md#5_positions/13_products::def::change)

**Definition (Small sections).**
Fix $\mathfrak r\ge3$ and put $B_\star=\lceil\mathfrak r^{7/4}\rceil$. Call a finite group small here if every nonabelian simple section has log order at most $B_\star$. An input for this calculation has one solvable permutation factor and individually named, faithful matrix groups in characteristic $p$, each small. Allow any subgroup with the action in [named](9_named.md#5_positions/9_named::def::named). Use $\mathfrak r$ to bound the widths $w_i$ and $\lceil\log(s+2)\rceil$, and $W$ to bound their total width. Assume
$$
                          \log|G_i|\le C \mathfrak r^{7/8}w_i
$$
for each $i$ with fixed $C$. The empty list is allowed.

---

<a id="5_positions/14_passive::lem::sections"></a>`lem::sections` << [def::small](#5_positions/14_passive::def::small)

**Lemma (Closure and the enumeration terminal).**
Smallness is equivalent to the same bound on the nonabelian composition factors. It passes to products, extensions, sections and subgroups. With only a solvable permutation group left, a cyclic comparison is polynomial in the data, including for a projective action.

**Proof.**

1. **Sections.** For a subgroup surjecting onto a nonabelian simple group, intersect it with the normal subgroup in an extension. That intersection either surjects or is killed. Thus the simple group is a section of the kernel or the quotient. Iterate down a composition series and use that section orders cannot increase. The converse holds since every composition factor is a section. These arguments give the closure assertions with the same threshold.

2. **A projective label.** Send a subspace $X\le V$ to the space of endomorphisms with image contained in $X$. This encodes $X$, by taking the sum of their images. Right conjugation of endomorphisms by matrix lifts is a genuine representation since scalars cancel. It carries the encoding of $X$ to that of $X\rho(g)$. Compare the encodings of $xC$ and $yC$ by [solvable_cost](../3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) and recover a unit by [operations](9_named.md#5_positions/9_named::lem::operations). The group here is a subgroup of the given solvable permutation group, on its faithful domain. $\blacksquare$

---

<a id="5_positions/14_passive::lem::parameters"></a>`lem::parameters` << [def::small](#5_positions/14_passive::def::small), [5_positions/13_products::def::change](13_products.md#5_positions/13_products::def::change)

**Lemma (Parameters after a change).**
In this calculation take all listed positions as active, with
$$
                      t=\lceil\mathfrak r^{1/8}\rceil .
$$
After at most eight changes by [product_change](13_products.md#5_positions/13_products::thm::product_change), the current total width is $O(W)$, the maximum width and the log position count are $O(\mathfrak r)$, and all groups remain small. In each frame tree one may use $\mathfrak r_0=O(\mathfrak r)$, and
$$
 \begin{aligned}
    A&=O(\mathfrak r^{7/8}W),&
    e&=O(\mathfrak r^{15/8}),&
    v&=O(\mathfrak r^{9/8}),\\
    te&=O(\mathfrak r^2),&
    \sqrt{Av}&=O(\mathfrak r\sqrt W),&
    v+Av/M_0&=O(\mathfrak r^2+W).
 \end{aligned}
$$
The log index paid at one change is $O(W)$.

**Proof.**

1. **Initial list.** By [small](#5_positions/14_passive::def::small) and $w_i\ge1$ the claimed estimates for $A,e$ hold before any change. Every element order in a faithful matrix group here has logarithm at most $w_i$ by the matrix-power argument of [product_change](13_products.md#5_positions/13_products::thm::product_change). The claimed $v$ follows directly. Retaining a subset of positions preserves the upper bounds.

2. **New lists.** At one change the width bounds grow at most by absolute constants, which can be iterated eight times. The construction returns a new solvable permutation group and new positions with central matrix kernels. The gap needed at the next residual step still follows from [residual](12_tree.md#5_positions/12_tree::lem::residual), since it allows central kernels. The matrix and order assumptions in [tree](12_tree.md#5_positions/12_tree::def::tree) follow from [product_change](13_products.md#5_positions/13_products::thm::product_change). Each new position is central over a nonalternating simple section $T$ of the preceding group. By [sections](#5_positions/14_passive::lem::sections), $\log|T|\le B_\star$ and the position remains small.

   In the new model of dimension $h$ over the field of size $Q$,
   $$
       \log|T|\le \sqrt{B_\star}\sqrt{\log|T|}
                        \le \sqrt{B_\star}\,h\sqrt{\log Q}
                        \le \sqrt{B_\star}\,h\lceil\log Q\rceil.
   $$
   The position has log order $O(\log|T|)$, giving again $A=O(\mathfrak r^{7/8}W)$. The individual order even gives $e=O(\mathfrak r^{7/4})$ after a change. The log maximum element order remains bounded by a constant times its own width.

3. **Substitution.** Use $M_0\ge\sqrt{Av}$ and $M_0\le1+2e+\sqrt{Av}$. Then
   $$
               M_0+4te+v+Av/M_0
                  =O(\mathfrak r^2+\mathfrak r\sqrt W)
                  =O(\mathfrak r^2+W).
   $$
   Keeping the term $4te$ uses the smaller bound on $e$ before multiplying by $t$. The log index in [product_change](13_products.md#5_positions/13_products::thm::product_change) is $O(W)$ since $\log^3(\mathfrak r+2)/\mathfrak r^{1/8}$ is bounded. $\blacksquare$

---

<a id="5_positions/14_passive::thm::passive"></a>`thm::passive` << [def::small](#5_positions/14_passive::def::small), [5_positions/12_tree::def::gap](12_tree.md#5_positions/12_tree::def::gap)

**Theorem (Small-section comparison).**
A full cyclic comparison of [small](#5_positions/14_passive::def::small), including the correcting unit, takes $2^{O(W+\mathfrak r^2)}N^{O(1)}$ deterministic bit operations.

**Proof.**

1. **A single tree.** Apply [frame_tree](12_tree.md#5_positions/12_tree::thm::frame_tree) with $c_i=2b_i$ and $c_0=0$. At this invocation with incoming prime dimension $m$ the number of positive nodes is bounded by
   $$
               m^2\,2^{O(W+v+Av/M_0)}
                        \le m^2\,2^{O(W+\mathfrak r^2)}
   $$
   by [parameters](#5_positions/14_passive::lem::parameters). The raw enumeration of each batch has exponent at most a constant times $M_0+4te$, covered by the same estimate. At a small-mass terminal try the at most $2^{M_0}$ active values. Each leaves the solvable calculation of [sections](#5_positions/14_passive::lem::sections). Restore all active representatives.

2. **Eight changes.** At a residual node only the current solvable coordinate is passive. After a change it is the solvable radical of the preceding residual group. Hence the gap applies to every nontrivial perfect subgroup. Use [product_change](13_products.md#5_positions/13_products::thm::product_change) and take the new product as ambient in the next invocation. This first works for the action on the given subgroup only. The later seven changes may also use full new products as ambient groups. The actual calls are on the preimages supplied by the kernel theorem and need only their own actions. This lets the same frame tree handle all eight invocations.

   Let $U_j$ be the sum of $n_i^2\log Q_i$ at entry after $j$ changes. Removing positions does not increase it. Thus
   $$
              U_8\le(C_1/t)^8 U_0
                     \le C_1^8\mathfrak r W/t^8=O(W).
   $$
   After the eighth change enumerate the entire remaining active image, of log order $O(U_8)$ by [product_change](13_products.md#5_positions/13_products::thm::product_change). Finish on the solvable kernel by [sections](#5_positions/14_passive::lem::sections). Earlier stops, including absence of active positions, already have a complete solver.

3. **Total work.** Each node of a tree uses at most one residual invocation. A change takes at most $2^{O(W)}$ translates and at most $m$ positive calls per translate by the sum bound of [product_change](13_products.md#5_positions/13_products::thm::product_change). Each child has prime dimension at most that of its parent. Inside a tree, rebuild each call on its own complementary domains with current matrices in a prime-field basis and compressed generators. Thus the individual data sizes are bounded by a fixed polynomial in the incoming dimensions, fields and permutation data, independently of the tree depth.

   A change adds at most $2^{O(\mathfrak r^2)}$ times a fixed polynomial in current data, including the domain for the new solvable subgroup. There are at most eight changes. The product of the fixed powers of input sizes from these eight stages still has an absolute exponent. Combining the tree count and the local costs proves the displayed bound, with a full coset on each return. $\blacksquare$
