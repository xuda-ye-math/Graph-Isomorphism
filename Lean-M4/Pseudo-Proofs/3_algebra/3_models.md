---
namespace: 3_algebra/3_models
imports:
  - ../1_model/1_target.md
  - ../2_groups/5_compact.md
  - 1_fields.md
---

# Linear models of simple groups

Two estimates on a matrix model have different uses. Its number of matrices controls the work of finding it from a multiplication table. Its number of vectors controls the price of one mark. We also need small commuting subgroups whose positions can be exchanged within the simple group. All constants below are absolute.

<a id="3_algebra/3_models::def::classical"></a>`def::classical` << [3_algebra/1_fields::def::field_data](1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Definition (Large classical models).**
Write $h\ge16$ for the natural dimension, $q$ for the field parameter and $Q$ for the size of the matrix field. Take $\widetilde T$ to be one of the following groups before passage to scalar classes.

- The special linear group of dimension $h$ over $\mathbb F_q$.
- The special unitary group over $\mathbb F_{q^2}$ for the involution $z\mapsto z^q$.
- A symplectic group of even dimension over $\mathbb F_q$.
- The derived group of the full isometry group of a nonsingular quadratic form over $\mathbb F_q$, of either type in even dimension, or in odd dimension with $q$ odd.

Thus $Q=q^2$ in the unitary case and $Q=q$ otherwise. The simple group is the image modulo scalar matrices.

---

<a id="3_algebra/3_models::lem::families"></a>`lem::families` << [1_model/1_target::as::classification](../1_model/1_target.md#1_model/1_target::as::classification), [1_model/1_target::def::models](../1_model/1_target.md#1_model/1_target::def::models), [def::classical](#3_algebra/3_models::def::classical), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (The remaining families).**
A nonabelian simple group $T$ outside the alternating family either has a large classical model or satisfies $\log|T|=O(\log\mu(T))$.

**Proof.**

Apply [alternatives](../1_model/1_target.md#1_model/1_target::lem::alternatives). In the bounded case $\log|T|\le\log\max(360,B)$, which is at most an absolute multiple of $\log\mu(T)$ since $\mu(T)\ge2$. For the remaining cases we use the finite simple group family description<sup>[Guo](../references.md#references::ref::Guo)</sup> and the classical realizations of [DKST](../references.md#references::ref::DKST). These results are used with the usual Lie types. Recognizing those types from the concrete family definitions is a separate mathematical step from the coverage premise.

In odd dimension over fields of even characteristic the corresponding simple orthogonal groups are already covered by the symplectic series. Sporadic groups, the Tits group and the finitely many small exceptional isomorphism cases can be bounded by an absolute constant since $\mu(T)\ge2$.

In the remaining Lie families of bounded rank $s$ the least degree $e$ of a nontrivial irreducible complex representation satisfies $|T|<e^{8s^2}$ by [GPS](../references.md#references::ref::GPS). The permutation representation on the cosets of a subgroup of index $\mu(T)$ is nontrivial. Complete reducibility over the complex numbers gives $e\le\mu(T)$. The exceptional Lie types have rank at most eight, and classical models with $h<16$ have rank at most fifteen. This gives one absolute constant throughout. $\blacksquare$

---

<a id="3_algebra/3_models::lem::hyperbolic"></a>`lem::hyperbolic` << [def::classical](#3_algebra/3_models::def::classical), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (A large matrix group inside the model).**
In a large classical model of $T$ there is a homomorphism from $\operatorname{SL}_j(q)$ to $\widetilde T$ acting naturally on a $j$-space, with $j\ge(h-2)/2$. The upper unitriangular matrices still embed after passing to $T$. Consequently
$$
             h^2\log Q\le64\log|T|,\qquad h\log Q=O(\log\mu(T)).
$$

**Proof.**

1. **Paired spaces.** For the linear group take $j=h$. For the other groups take $j$ hyperbolic pairs. The forms<sup>[Harrigan](../references.md#references::ref::Harrigan)</sup> on rows $(x,y)$ in the paired spaces can be written
   $$
     x(y')^{\mathsf T}-y(x')^{\mathsf T},\qquad
     x((y')^q)^{\mathsf T}+y((x')^q)^{\mathsf T},\qquad
     xy^{\mathsf T},
   $$
   respectively in the symplectic, Hermitian and quadratic cases. Take $j=h/2$ in the symplectic and split even orthogonal cases, $j=\lfloor h/2\rfloor$ for unitary and odd orthogonal groups, and $j=h/2-1$ in the nonsplit even orthogonal case. Complete the form by a nonsingular line where needed, or by the anisotropic plane given by the norm from $\mathbb F_{q^2}$ to $\mathbb F_q$ in the nonsplit case.

   A matrix $A\in\operatorname{SL}_j(q)$ acts by $A$ and $(A^{-1})^{\mathsf T}$ on the two spaces, fixing the rest. Its entries on the first space lie in the subfield in the unitary case. These maps preserve the displayed forms and have determinant one. For the orthogonal groups they lie in the derived group since $\operatorname{SL}_j(q)$ is perfect. Indeed elementary additions generate by row reduction, using signed swaps and reciprocal scalings on pairs of rows. In dimension two the product
   $$
          E_{12}(a) E_{21}(-a^{-1}) E_{12}(a)
          =\begin{pmatrix}0&a\\-a^{-1}&0\end{pmatrix}
   $$
   gives both operations by taking products and inverses. For $j\ge3$ each addition $E_{uv}(a)$ is a commutator of $E_{uz}(a)$ and $E_{zv}(1)$ with $z$ distinct from $u,v$.

2. **Order.** An upper unitriangular matrix acting as a scalar is the identity. Thus $|T|\ge q^{j(j-1)/2}$. Since $h\ge16$, we have $j\ge7$, $j\ge h/4$ and $j-1\ge h/4$. With $Q\le q^2$ this gives the first estimate.

3. **One row.** The subgroup supported above the diagonal in the first row is the additive group of $\mathbb F_q^{j-1}$. The matrices $\operatorname{diag}(1,A)$ for $A\in\operatorname{SL}_{j-1}(q)$ permute its nontrivial complex characters transitively. Indeed for a fixed nontrivial additive character $\chi$ of $\mathbb F_q$ the characters are $x\mapsto\chi(xu)$ for columns $u$. Distinct columns give distinct characters since a nonzero linear functional is onto. The number of columns is the number of characters. The special linear group is transitive on nonzero columns by extending to bases and correcting the determinant in another direction.

   Restrict the faithful complex permutation representation of degree $\mu(T)$ to this row subgroup. The commuting matrices of finite order are simultaneously diagonalizable and some nontrivial character occurs. Hence all $q^{j-1}-1$ nontrivial characters occur. This lower bound on $\mu(T)$ gives the second estimate since $j-1\ge h/4$. $\blacksquare$

---

<a id="3_algebra/3_models::prop::models"></a>`prop::models` << [def::classical](#3_algebra/3_models::def::classical), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum), [3_algebra/1_fields::def::field_data](1_fields.md#3_algebra/1_fields::def::field_data)

**Proposition (Construction from a table).**
Given a multiplication table of a nonabelian simple $T$ other than $A_j$ for $j\ge7$, a deterministic algorithm either certifies $\log|T|=O(\log\mu(T))$ or constructs a listed linear group $\widetilde T\le\operatorname{GL}_h(Q)$ with a surjection onto $T$, scalar kernel, and
$$
             h\log Q=O(\log\mu(T)),\qquad
             |\operatorname{GL}_h(Q)|\le |T|^{64}.
$$
The time is polynomial in the table size. One can list every fiber and evaluate every lift.

**Proof.**

1. **Search.** Put $t=|T|$. Try the families of [classical](#3_algebra/3_models::def::classical) with $h\ge16$ and $Q^{h^2}\le t^{64}$. The comparison uses integer powers. It is enough to try $h\le64\lceil\log(t+1)\rceil$ and prime powers $q\le t^{64}$. Construct the fields by [field_extension](1_fields.md#3_algebra/1_fields::lem::field_extension), with the characteristic bounded by $q$. The cost of enumerating field elements here is paid from the table of $T$.

   Test all matrices for invertibility, determinant and preservation of the specified form. For the orthogonal models form the full isometry group first and generate its derived group by closing the set of commutators. Test quadratic forms as quadratic forms, including the values on basis vectors in characteristic two. The residual norm plane uses only a quadratic extension. All tests, table constructions and quotients by scalar matrices are polynomial in $t$.

2. **Identification.** By [GK](../references.md#references::ref::GK) find a generating pair in $T$ by trying all pairs. For each candidate quotient of order $t$, try all pairs as images, propagate by multiplication along the generator graph and verify the resulting bijection on the multiplication tables. A match gives all the asserted data by [hyperbolic](#3_algebra/3_models::lem::hyperbolic). If none matches, [hyperbolic](#3_algebra/3_models::lem::hyperbolic) ensures that no large classical model was missed. Apply [families](#3_algebra/3_models::lem::families), also allowing the two bounded groups $A_5,A_6$. $\blacksquare$

---

<a id="3_algebra/3_models::def::blocks"></a>`def::blocks` << [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Definition (Blocks with symmetric action).**
A quasisimple group is perfect with nonabelian simple quotient by its center. A family of $b\ge1$ such subgroups in $T$ has the required symmetry if distinct members commute elementwise and the normalizer of the family in $T$ induces every permutation of the members. We write $U$ for the common simple quotient up to isomorphism.

---

<a id="3_algebra/3_models::lem::small_blocks"></a>`lem::small_blocks` << [def::blocks](#3_algebra/3_models::def::blocks), [def::classical](#3_algebra/3_models::def::classical), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (Commuting blocks in a simple group).**
Every nonabelian simple $T$ has a family as in [blocks](#3_algebra/3_models::def::blocks) with
$$
                       \log|T|\le C b^2\log\mu(U).
$$
For $T=A_a$ one may take $b=\lfloor a/5\rfloor$ and $U=A_5$.

**Proof.**

1. **Alternating and bounded order relative to index.** Take the alternating groups on disjoint sets of five letters in $A_a$. A permutation of the sets can be made even by a transposition inside one set. Use $a\le9b$ and $\log|A_a|\le a\log a\le a^2$. For the small-order alternative of [families](#3_algebra/3_models::lem::families) use the singleton family $T$.

2. **Large classical groups.** In the $j$-space of [hyperbolic](#3_algebra/3_models::lem::hyperbolic) choose $b=\lfloor j/3\rfloor$ disjoint blocks of size three. The corresponding copies of $\operatorname{SL}_3(q)$ embed even in the projective image because a single block leaves at least one other basis vector fixed. They commute and have simple central quotient $U=\operatorname{PSL}_3(q)$<sup>[DKST](../references.md#references::ref::DKST)</sup>. A permutation of the blocks can be corrected to have determinant one by a diagonal map in a single block. This map normalizes every block group. Hence all permutations occur.

   Now $b$ is bounded below by an absolute positive multiple of $h$. We have $\log|T|\le2h^2\log q$. The subgroup $E_{13}(x)$ still has order $q$ as $x$ varies in the projective quotient $U$. By [GPS](../references.md#references::ref::GPS) in rank two, $\log q\le\log|U|\le32\log\mu(U)$, using the coset representation as in [families](#3_algebra/3_models::lem::families). This proves the estimate. $\blacksquare$
