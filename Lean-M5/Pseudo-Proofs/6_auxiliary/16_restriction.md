---
namespace: 6_auxiliary/16_restriction
imports:
  - ../3_algebra/1_fields.md
  - 10_paths.md
  - 14_components.md
  - 15_layers.md
  - 1_forest.md
  - 2_tables.md
  - 6_projections.md
  - 7_descent.md
---

# A restriction on a normalized group

The first comparison is in the semisimple residue algebra. The later ones are on successive radical layers. During the residue calculation it is important to allow both systems to depend on the whole permutation label, even though the earlier projection step used two independent sides.

## The first congruence

<a id="6_auxiliary/16_restriction::lem::residue"></a>`lem::residue` << [6_auxiliary/6_projections::def::history](6_projections.md#6_auxiliary/6_projections::def::history), [6_auxiliary/14_components::def::component](14_components.md#6_auxiliary/14_components::def::component), [6_auxiliary/14_components::def::requests](14_components.md#6_auxiliary/14_components::def::requests)

**Lemma (Residue comparison).**

Let $M$ be the algebra of a spanning history with target $u$. Assume $H=X\times Y$ also has the three-part presentation of [component](14_components.md#6_auxiliary/14_components::def::component). Put $J=\operatorname{rad} M$ and $W=M/J$. One can establish full success for $q p=u$ modulo $J$, impose a strict common history, or return a non-full permutation restriction. Only the last outcome can use recursive requests, within one family of [requests](14_components.md#6_auxiliary/14_components::def::requests) with budget $\dim_F W$.

**Proof.**

1. **Two systems in $W$.** Begin with $D_A=\bar A_M,D_B=\bar B_M$, the images of the two kernel algebras. Take permitted matrices $P=\bar p$ and $R=\bar q^{-1}$. Inversion converts the reverse product to the ordinary product. At a fixed label these matrices vary independently in their left coefficient unit cosets by [kernels](6_projections.md#6_auxiliary/6_projections::lem::kernels) and [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). Use generators of $H$, ignoring the unused factor on each side. The equation becomes $P=R\bar u$.

2. **Maintaining translations.** Keep two possibly smaller coefficient algebras $D_A,D_B$ normalized by their respective current systems. Store $v_A,v_B\in W^\times$, initially one. The current matrices $P,R$ represent the original residue matrices $P v_A,R v_B$. The equation is
   $$
                           P=R z,\qquad z=v_B\bar u v_A^{-1}.
   $$
   Every current matrix translates back to a permitted original matrix. All original congruence solutions are retained. If a right-side restriction returns a source subgroup with target representative $d$ over the identity, use the subgroup and replace $v_A$ by $d v_A$. Indeed the previous matrix is the new one times $d$. On the left use $d v_B$ in the same order. The current systems need only be defined over $H$. They may each depend on both original permutation factors.

   The order of every translation can be checked directly. The old equation is $P v_A=R v_B\bar u$. Cancelling $v_A$ on the right gives $P=Rz$. If for example $P=P_{\rm new}d$, then $\bar p=P_{\rm new}(d v_A)$, which explains the order in the update. The same order applies to $R$ since it records the **inverse** of the second residue.

3. **A radical in a coefficient algebra.** For either current algebra with nonzero radical $N_0$, the left ideal $W N_0$ is not two-sided by [ideal](15_layers.md#6_auxiliary/15_layers::lem::ideal). Its right stabilizer algebra $E$ in $W$ is proper. The matrix on the offending side is in $E^\times$ by normalization. For the right and left cases respectively the original matrices satisfy
   $$
   \begin{aligned}
      P\in E^\times&\ \Longrightarrow\
             \bar p\in E^\times v_A,\qquad
             \bar q\in v_B^{-1} z E^\times,\\
      R\in E^\times&\ \Longrightarrow\
             \bar p\in E^\times z v_A,\qquad
             \bar q\in v_B^{-1} E^\times .
   \end{aligned}
   $$
   This uses $\bar q=v_B^{-1}R^{-1}$. Take the full preimage of $E$ in $M$ and lift the two translating units by [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). For units the lifted coset conditions are equivalent to the residue conditions by inverse closure. Thus [cut](6_projections.md#6_auxiliary/6_projections::lem::cut) applies with a strictly smaller algebra.

   For the first row use $R=P z^{-1}$ and hence $R^{-1}=z P^{-1}$. For the second use $P=R z$. In either case one common proper algebra constrains both sides of the original equation. The two translations occur on opposite sides because the second residue is inverted.

4. **Two semisimple coefficients.** Use [component](14_components.md#6_auxiliary/14_components::thm::component) with the whole space $W$, source $1$ and target $z$. Each coefficient dimension is at most $\dim_F W$. A non-full permutation result terminates. A side restriction gives the update of step 2 and strictly decreases $\dim_F D_A+\dim_F D_B$. Full label success establishes the original congruence by the translation invariant. Then discard both temporary systems and translations. The next step uses all source lifts for the congruence in the original history. $\blacksquare$

---

## Combining all layers

<a id="6_auxiliary/16_restriction::thm::restrict"></a>`thm::restrict` << [6_auxiliary/1_forest::def::normal](1_forest.md#6_auxiliary/1_forest::def::normal), [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair), [6_auxiliary/14_components::def::requests](14_components.md#6_auxiliary/14_components::def::requests)

**Theorem (Normalized restriction).**

For a normalized group with $\delta=1/12$, a two-unit vector problem on $s$ letters in dimension $m$ admits a restriction algorithm. It uses at most one family of [requests](14_components.md#6_auxiliary/14_components::def::requests), only in case of a non-full answer. The single request has strictly smaller dimension than $m$. The fewer-letter family also permits one terminating non-full restriction on at most $2s/3$ letters in the original dimension. Separate work takes $2^{O(s)}N^{O(1)}$ deterministic bit operations.

**Proof.**

1. **Two partitions of the same group.** In dimension zero decide directly. For a trivial group use [specified](2_tables.md#6_auxiliary/2_tables::lem::specified). Otherwise form three independent parts by [forest](1_forest.md#6_auxiliary/1_forest::thm::forest), keeping this partition fixed for all component comparisons. Its parts inherit the requisite series by [series](1_forest.md#6_auxiliary/1_forest::def::series). Independently choose the two sides of [descent](7_descent.md#6_auxiliary/7_descent::thm::descent). A failed projection ends with at most one restriction on a smaller degree. Otherwise obtain a spanning history with
   $$
                              \dim_F M\le\dim_F M_0<m .
   $$
   Generator lifts and all requested physical kernel lifts are effective by [kernels](6_projections.md#6_auxiliary/6_projections::lem::kernels), [projection](6_projections.md#6_auxiliary/6_projections::thm::projection) and [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). No generating set for a unit group is required.

   Both partitions describe the same permutation label. The two-part split produces the independent variables of a history. In a component test a generator of a three-part factor is simply expressed in the current generators of $H$, and both systems are evaluated on that same word. The two partitions need not refine one another.

2. **Residue and layers.** Run [residue](#6_auxiliary/16_restriction::lem::residue). Upon full success modulo $J=\operatorname{rad}M$, lift from $J^i$ to $J^{i+1}$ by [layer](15_layers.md#6_auxiliary/15_layers::thm::layer) whenever $J^i\ne0$. At every stage use the full prior congruence in the current history. Realign by [align](15_layers.md#6_auxiliary/15_layers::lem::align). The layer comparison charges only
   $$
                        \dim_F C_0\le\dim_F C\le\dim_F U_i
                                            \le\dim_F M<m .
   $$
   A non-full permutation restriction is necessary for every exact solution, so return it. Use a strict common cut in the coordinates of the current history. The residue and layer procedures already compose the identity-label changes back. If old images are $p v,w q$, then $p\in E^\times a$, $q\in b E^\times$ give translating units $a v,w b$. Use [cut](6_projections.md#6_auxiliary/6_projections::lem::cut) and restore the spans by [projection](6_projections.md#6_auxiliary/6_projections::thm::projection). On success restart at the residue of the strictly smaller history.

   When no such cut intervenes, nilpotence gives $J^i=0$ after at most $\dim_F M+1$ steps, since equality of consecutive powers would persist. Full success there is exact success for every label.

   In particular full success modulo $J^{i+1}$ is a statement about existence of lifts at **each** permutation. When advancing to the next level rebuild the lifts for this congruence in the original history. A temporary subgroup used to prove success at an earlier level need not be a description of the whole solution set for future constraints. Only a returned common history cut changes the history itself.

3. **Counting and storage.** There are at most $m$ strict history decreases. Between these, at most $2m$ residue coefficient decreases occur. Each subsequent layer has at most $m$ decreases of its current kernel algebra. Every component test uses the same three-part group and a space of dimension strictly below $m$. Projections and component comparisons make recursive requests only at a terminating failure. This yields the four asserted bounds, including strict decrease in the single case.

   Keep the original vector space fixed for histories and use fresh bases in every subalgebra. Store products as actual matrices. Build quotient and tensor spaces anew at each layer from data of dimension at most $m$. Compute field coordinates by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) and [refresh](2_tables.md#6_auxiliary/2_tables::lem::refresh). All loops thus cost a fixed polynomial in the original explicit data times $2^{O(s)}$ apart from recursive answers.

   Each ordinary request uses compressed permutation generators, their lift matrices, two vectors and at most the square of the requested dimension in basis matrices for each algebra. Compression evaluates lifts by [words](2_tables.md#6_auxiliary/2_tables::lem::words), with projective discrepancies absorbed by the units.

   In the orbit family the translator and entry formulas of [rectangle](7_descent.md#6_auxiliary/7_descent::thm::rectangle) or [paths](10_paths.md#6_auxiliary/10_paths::thm::paths) give this same format on normalized subgroups. Settle zero-dimensional entries locally. For positive dimensions the extension degree is bounded by the charged dimension. These size bounds also apply when answers are stored as compressed cosets. $\blacksquare$
