---
namespace: 6_auxiliary/12_subfields
imports:
  - ../3_algebra/1_fields.md
  - 11_batches.md
  - 2_tables.md
  - 6_projections.md
  - 7_descent.md
---

# Subfield forms and simultaneous scalars

The algebra attached to a leaf may be linear only over the base field. Passing to its span over the center field can lose a proper condition. The case of full span has a concrete description by a Frobenius map. Ratios of two such maps eliminate the common scalar ambiguity of an identity word.

## The full-span case

<a id="6_auxiliary/12_subfields::lem::form"></a>`lem::form` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Lemma (Subfield form).**

For the cosets of [cosets](11_batches.md#6_auxiliary/11_batches::def::cosets), one can either enlarge all leaf algebras to proper $K_i$-algebras with permutation-indexed cosets retaining all solutions, or put each leaf algebra in the form
$$
                      C_z=\operatorname{Mat}_p(K_{0,i})
$$
in a suitable $K_i$-basis depending on $z$. Here $K_{0,i}$ is a proper subfield of $K_i$ containing $F$, common to all leaves above $i$ and carried to the other such subfields by the field motions.

**Proof.**

1. **Linear spans.** The spans $K_i C_z$ are algebras and are carried to one another by the source comparisons. If one is proper, all are. Enlarge the kernels and retain the given witnesses. Every old defect unit lies in the corresponding enlarged algebra. In particular any identity word gives the new unit group, since its simultaneous scalar belongs to that group. Thus the cosets descend to permutations and retain the original solutions on words.

   To see descent explicitly, write $\widetilde C_z=K_i C_z$. At an identity word $d$ the old coset contains $c_{i,d}$, so the enlarged coset is $\widetilde C_z^\times c_{i,d}=\widetilde C_z^\times$. Any two words for one permutation differ by such a word followed by free cancellation. Composing with this unit group leaves the enlarged coset unchanged. This argument uses the common scalar hypothesis before discarding word data.

2. **Full span.** Otherwise abbreviate $C_z,K_i$ by $C,K$. The $K$-span of $\operatorname{rad} C$ is a nilpotent ideal of the full matrix algebra, hence zero. The center of $C$ commutes with its full span and lies in $K$ as scalars. By [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) the semisimple decomposition has one factor, since the center has no nontrivial idempotents. It is a matrix algebra over a subfield $K_0$ of $K$.

   If $J=\operatorname{rad} C$, then $(KJ)^a\subseteq KJ^a$ for every $a$ because scalars commute with $C$. The ideal $KJ$ is therefore nilpotent. Simplicity implies it is zero, so $J=0$.

   If the matrix algebra over $K_0$ has size $h$, its $h^2$ matrix units span $KC$ over $K$. This gives $p^2\le h^2$. Their $h$ nonzero diagonal images also give $h\le p$, so $h=p$.

   Choose matrix units of $C$. Their diagonal images on $P(i)$ have equal positive rank and the other units identify each with the first. In these coordinates their $K$-span acts by repeated copies of ordinary matrix units. Fullness forces rank one on each diagonal, giving the displayed form. Properness implies $K_0<K$. The orders of the subfields agree by transitivity and conjugation. In any center field the subfield of a given order $q_0$ is uniquely defined by $t^{q_0}=t$, proving the assertion. $\blacksquare$

---

<a id="6_auxiliary/12_subfields::lem::ratios"></a>`lem::ratios` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets), [6_auxiliary/11_batches::def::arrows](11_batches.md#6_auxiliary/11_batches::def::arrows)

**Lemma (Ratios of Frobenius maps).**

In the subfield case use the power map $\phi_i:t\mapsto t^{q_0}$, $q_0=|K_{0,i}|$. There are invertible $\phi_i$-semilinear maps $J_z$ whose commutants among $K_i$-linear matrices are $C_z$. If some $M_{z,y}=J_z J_y^{-1}$ at a common center is nonscalar, then one transitive orbit of ordered pairs supplies necessary conditions of the form
$$
                   S_i^{-1}M_{z,y}S_i
                       =M'_{z^h,y^h}\beta_{z,y,h}
$$
for target comparisons, with the unprimed version for source comparisons. The $\beta$ obey a genuine semilinear composition law on permutations. Equivalently these conditions are arrows with output dimension $2p$ over $K_i$ and a proper source projection somewhere. There are at most $w^2$ new leaves per center.

**Proof.**

1. **Post-scalars.** Use the coordinatewise power map in the basis from [form](#6_auxiliary/12_subfields::lem::form). Entrywise fixedness proves the commutant description. Any other invertible $\phi_i$-semilinear map centralizing $C_z$ is proportional to $J_z$, since their ratio centralizes the full $K_i$-span. Set $J'_z=V_z^{-1}J_z V_z$ and $M'_{z,y}=J'_z(J'_y)^{-1}$.

   Conjugating the source Frobenius map gives
   $$
                    U_{z,h}^{-1}J_z U_{z,h}=J_{z^h}\alpha_{z,h}.
   $$
   The field motions commute with the power maps. The formula holds for every member of the source coset, and for a target comparison with $J'_{z^h}$ in place of $J_{z^h}$. The scalar is determined by one nonzero coordinate. On words it satisfies
   $$
                    \alpha_{z,gh}
                       =\alpha_{z^g,h}\gamma_{i^g,h}(\alpha_{z,g}).
   $$

   For the composition law, conjugate first by $U_{z,g}$ and then by $U_{z^g,h}$. The second conjugation applies $\gamma_{i^g,h}$ to the old post-scalar. A left defect in $C_z^\times$ centralizes $J_z$, so it disappears. For the target map there is one further conjugation by $V_{z^h}$, which fixes that scalar since $V_{z^h}$ is linear.

2. **Removing the ambiguity.** In the ratio the intervening scalar passes through the inverse Frobenius, yielding
   $$
                    \beta_{z,y,h}=
                       \phi_{i^h}^{-1}(\alpha_{z,h}/\alpha_{y,h}).
   $$

   Indeed the same $S_i$ occurs at both leaves. Thus

   $$
   \begin{aligned}
    S_i^{-1}J_z J_y^{-1}S_i
       &=(J'_{z^h}\alpha_{z,h})(J'_{y^h}\alpha_{y,h})^{-1}\\
       &=J'_{z^h}(\alpha_{z,h}/\alpha_{y,h})(J'_{y^h})^{-1}\\
       &=M'_{z^h,y^h}\phi_{i^h}^{-1}(\alpha_{z,h}/\alpha_{y,h}).
   \end{aligned}
   $$

   The exponent $-1$ on $\phi$ in this formula means the inverse field automorphism. There is no inversion of the quotient of scalars in that step.

   These scalars obey the same composition law. For an identity-permutation word $d$ take the common $c_{i,d}$ of [cosets](11_batches.md#6_auxiliary/11_batches::def::cosets). Its conjugation multiplies every $J_z$ above $i$ on the right by $\phi_i(c_{i,d}^{-1})c_{i,d}$. Thus $\beta_{z,y,d}=1$. The pair motions descend to permutations, with no requirement that each $\alpha$ separately descend.

3. **Arrow realization.** Take the orbit of a pair with nonscalar ratio. Use the arrow $v\mapsto(v,vM_{z,y})$ and its primed version, writing the output as $P(i)\otimes_{K_i}K_i^2$. On the last factor use entrywise $\gamma_{i,h}$ followed by $\operatorname{diag}(1,\beta_{z,y,h}^{-1})$.

   On an input row $v$, equality of the two first coordinates gives $vT=vS_i$ for every $v$. With $T=S_i$, the second coordinates say $M_{z,y} S_i\beta_{z,y,h}^{-1}=S_i M'_{z^h,y^h}$. Multiplying by $S_i^{-1}$ on the left and by $\beta_{z,y,h}$ on the right recovers the stated equation.

   This is a genuine motion. The first coordinate forces the free output map to be $S_i$. The second imposes exactly the ratio equation. At the identity even singular center maps must centralize the selected matrix. A nonscalar value gives a proper centralizer by the matrix unit test. $\blacksquare$

---

## Equal forms at each center

<a id="6_auxiliary/12_subfields::lem::common"></a>`lem::common` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Lemma (Testing equality of cosets).**

If all the source ratios of [ratios](#6_auxiliary/12_subfields::lem::ratios) at common centers are scalar, one can reject, return a proper containing coset of permutation labels, or compute a full relaxation. No recursive vector requests are needed.

**Proof.**

1. **Reducing to pairs.** All $J_z$ over $i$ are proportional, so their commutants agree. Denote the algebra there by $C(i)$. Reject if the target algebras $C'_z=V_z^{-1} C_z V_z$ fail to agree at any center. A single map from the preimage center would conjugate the same source algebra to all of them.

   For each ordered pair above one center require simultaneous membership in its two comparison cosets. An intersection is nonempty precisely when the two cosets of the common unit group are equal. Thus all pairs together are equivalent to all leaves. Comparisons compose and invert on words. In the ternary product the two final $V$ maps at the common target cancel, giving compatibility.

   At fixed $h$ these sets are right cosets of **one and the same** $C(i)^\times$. If a map lies in two of them, each is the full set of left translates of that map by $C(i)^\times$. In particular pairwise intersection implies a common witness for the whole family, including a family consisting of just one leaf. This implication would fail for general subgroups.

   Common scalars on identity words make this a permutation table. Test fullness by equality of the cosets for the source generators and for the identity to the target, testing right quotients of representatives in the algebra. On success the common witnesses give the desired relaxation with the original proper $C(i)$, including the common scalars on words.

2. **A small abelian image.** On failure compute the exact pair table. For a movement of an ordered pair $(z,y)$ choose a transporter, or use an empty entry if none exists. Split further into $G\tau$ with $G$ the kernel of the field action in the pair stabilizer. There are at most $2^s$ branches by [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian). The $K_i$-linear normalizer $D$ of $C(i)$ satisfies
   $$
                        D=C(i)^\times K_i^\times .
   $$
   Indeed in the subfield basis each normalizer induces an automorphism fixing subfield scalars. By [inner](7_descent.md#6_auxiliary/7_descent::lem::inner) it is implemented inside $C(i)^\times$. Removing this conjugation leaves a matrix commuting with the full span. Hence $D/C(i)^\times$ is abelian.

   Denote classes in this quotient by brackets. For words $g$ above $G$ form
   $$
                    \Delta(g)=[U_{z,g}]\,[U_{y,g}]^{-1}.
   $$
   Each class is multiplicative on such words. Their ratio is trivial on all identity-permutation words by the simultaneous scalars. Thus $\Delta$ is a homomorphism on $G$. Put $R_z=U_{z,\tau}V_{z^\tau}$ and similarly $R_y$. Then $R_z R_y^{-1}\in D$ by equality of destination algebras. Comparing $U_{z,g}R_z$ with $U_{y,g}R_y$ in the quotient gives exactly
   $$
                    \Delta(g)=[R_z R_y^{-1}]^{-1}.
   $$

   For clarity, both $R$'s have the same field map. Their quotient is linear and normalizes $C(i)$ because both conjugate it to the same target algebra. Equality of the two cosets for $g\tau$ says

   $$
       U_{z,g} (R_z R_y^{-1}) U_{y,g}^{-1} \in C(i)^\times .
   $$

   Taking classes in the abelian quotient gives the displayed equation. Its right side can be compared with image elements without computing a generator of the multiplicative group of the field.

3. **Table solution.** Enumerate the image of $\Delta$ of order at most $2^s$ by [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian). Test class equality by membership of an invertible quotient matrix in $C(i)$. Keep representatives and kernel generators by [words](2_tables.md#6_auxiliary/2_tables::lem::words). Translate the empty or coset answers by $\tau$ and combine by ternary closure as in [batch](11_batches.md#6_auxiliary/11_batches::lem::batch). Solve the table by [tables](2_tables.md#6_auxiliary/2_tables::lem::tables). The failed fullness test guarantees rejection or a proper answer. $\blacksquare$

---

<a id="6_auxiliary/12_subfields::thm::subfields"></a>`thm::subfields` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Theorem (Subfield reduction).**

In deterministic $2^{O(s)}N^{O(1)}$ bit operations without recursion, leaf cosets give a restriction, a full relaxation, or one of these necessary systems retaining the actual center maps in both problems.

- Proper $K_i$-algebras with permutation cosets on the original leaves.
- The ratio equations of [ratios](#6_auxiliary/12_subfields::lem::ratios) on one transitive orbit of at most $u w^2$ ordered pairs.

**Proof.**

Apply [form](#6_auxiliary/12_subfields::lem::form), then [ratios](#6_auxiliary/12_subfields::lem::ratios) and [common](#6_auxiliary/12_subfields::lem::common) as applicable. The only loops beyond polynomially many matrix and field operations are the bounded field and quotient searches and the compatible table algorithm. Power maps use binary powering. Compute a word representative for all leaves at each circuit gate, transporting its index before taking the next matrix. The coset laws absorb changes of representatives. Both remaining systems are defined on permutations and still contain the original maps for every chosen word. $\blacksquare$

---

## A direct test on ordered pairs

<a id="6_auxiliary/12_subfields::lem::pair_closure"></a>`lem::pair_closure` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Lemma (Closing the intersection of two leaf algebras).**

Write $v=uw$ for the original number of leaves. In the full-span case of [form](#6_auxiliary/12_subfields::lem::form), one may work directly with pairs above a common center. In deterministic $2^{O(s)}N^{O(1)}$ bit operations one obtains rejection, a proper containing coset, a full relaxation, or a transitive necessary system of at most $v^2$ leaves with proper $K_i$-linear kernels. The system preserves the centers, their dimensions and all original solutions with their actual center maps. No recursive comparison is needed.

**Proof.**

1. **Pair tests.** For an ordered pair $(z,y)$ above $i$ require a common map in its two source sets, or in its two target sets. For prescribed representatives $U,V$ with the same field motion this asks for
   $$
                  aU=bV,\qquad a\in C_z^\times,\quad b\in C_y^\times .
   $$
   Equivalently $a(UV^{-1})b^{-1}=1$. The middle matrix is linear, and left and right multiplication commute on the matrix space. Thus [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) supplies witnesses whenever the test passes. The test is independent of the chosen word for the movement since changing the word multiplies both sets by a common scalar.

   Test the identity to the target and all source generators on every pair. If a target test fails, the identity cannot pass on the orbit of that pair. If a source generator fails, two target passes leading to the same destination would compose with an inverse to give the missing source map. Thus the labels passing all target tests on this orbit form a proper set in either failure case.

2. **Solving a failed orbit.** Let $P$ stabilize an ordered pair. We show that every element of its second derived subgroup $P''$ passes the source test there. The field motion is trivial on $P'$ since the automorphism group of the finite field is abelian. For a word over $P'$ each leaf representative is consequently a linear normalizer of its own subfield algebra. By the normalizer calculation in [common](#6_auxiliary/12_subfields::lem::common) its coset contains a scalar. These two scalars may differ.

   In a commutator of two such words take the scalar representatives at each leaf and their inverses. Both products are the identity. Products of commutators therefore admit a common witness. Passing to any other word over the same element preserves simultaneous feasibility. It follows that a target entry between two pairs is constant on sets $P''\tau$ inside the transporter from the first to the second.

   Compute each derived subgroup by closing the generator commutators under conjugation, retaining a new generator only when it enlarges the subgroup. Each strict enlargement at least doubles its order. By [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian) twice,
   $$
                         [P:P'']=[P:P'][P':P'']\le 2^{2s}\le 2^{4s}.
   $$
   Enumerate these cosets with [words](2_tables.md#6_auxiliary/2_tables::lem::words), shift by one transporter and apply the pair test once per coset. Nonempty entries are cosets by composition with inverses, and the same composition gives ternary compatibility. If $r_0$ is one passing representative, the entry is $L r_0$, where $L$ is generated by $P''$ and the elements $r r_0^{-1}$ for all passing representatives $r$. Indeed these elements lie in the source subgroup by composition, and $Lr_0$ contains each passing set $P''r$. Solve the resulting compatible table by [tables](2_tables.md#6_auxiliary/2_tables::lem::tables). It contains every original target solution.

3. **A successful orbit.** If all tests pass, composition supplies pair witnesses over every word. If the kernels above each center agree, pairwise intersections of cosets of the same unit group give a common map as in [common](#6_auxiliary/12_subfields::lem::common). Otherwise choose a pair with $C_z\ne C_y$ and keep its orbit. The common kernel at that pair is $(C_z\cap C_y)^\times$ by inverse closure. Use the computed pair witnesses on the generators and at the identity to the target. Composition transports the intersections.

   Both algebras have dimension $p^2$ over the same scalar subfield $K_{0,i}$ by [form](#6_auxiliary/12_subfields::lem::form). Their intersection is a $K_{0,i}$-space of dimension strictly less than $p^2$. Its $K_i$-span is therefore proper too. Enlarge each intersection to this span as in the first part of [form](#6_auxiliary/12_subfields::lem::form). This absorbs the scalar discrepancies, so the new system descends to permutations and retains every genuine map. Its orbit has at most $v^2$ entries, and no center space has been enlarged. $\blacksquare$
