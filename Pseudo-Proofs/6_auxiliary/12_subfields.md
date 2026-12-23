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

The algebra attached to a leaf may be linear only over the base field. Passing to its span over the center field can lose a proper condition. When two distinct leaf algebras each span the full matrix algebra, intersect them before taking the span. The two leaves must admit the same map, a condition one can test before making any recursive request.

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

## One map for two leaves

<a id="6_auxiliary/12_subfields::lem::pair_closure"></a>`lem::pair_closure` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Lemma (The pair table).**

In the full-span case of [form](#6_auxiliary/12_subfields::lem::form), take an orbit of ordered pairs $(z,y)$ above a common center, allowing $z=y$. The labels admitting a common target map for the two leaves of each pair, independently from pair to pair, form an empty set or a computable coset. The deterministic bit cost is $2^{O(s)}N^{O(1)}$ without recursive comparisons.

**Proof.**

1. **One entry.** For a prescribed movement, let $U,V$ represent the two source cosets or the two target cosets. Their field motions coincide. A common map amounts to
   $$
      aU=bV\quad\Longleftrightarrow\quad a(UV^{-1})b^{-1}=1,
      \qquad a\in C_z^\times,\quad b\in C_y^\times .
   $$
   The middle matrix is $K_i$-linear. On the underlying $F$-space of matrices, left multiplication by $C_z$ and right multiplication by $C_y$ commute. Apply [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) with trivial permutation group to test the equality and recover a common map. Changing the word multiplies both sets by the same center scalar, preserving feasibility.

   The entries form a compatible table. Two target passes with the same destination compose with the inverse of the second to give a source pass, since the target identifications cancel at both leaves. Composing with a third target pass gives the rectangle law. In particular a nonempty entry is a right coset of the source success subgroup at its starting pair.

2. **A subgroup passing every source test at the pair.** Let $J$ stabilize $(z,y)$. The group $J'$ fixes $K_i$ pointwise because the field automorphism group is abelian. Above a word representing an element of $J'$, the first leaf representative is a linear normalizer of $C_z$. It fixes the scalars of $K_{0,i}$ and acts on $C_z$ by an inner automorphism by [inner](7_descent.md#6_auxiliary/7_descent::lem::inner). Removing the inner part leaves a matrix centralizing the full span. Thus the source coset contains a scalar. The same holds at $y$, possibly with a different scalar.

   For a commutator of two such words use those scalars and their inverses at each leaf. Both products are the identity. Products of commutators therefore have a common witness, and changing the word preserves this property. Every element of $J''$ passes the source test. Twice applying [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian) gives
   $$
                   [J:J'']=[J:J'][J':J'']\le 2^{2s}.
   $$

3. **Computing the table.** For each reachable destination take one transporter $\tau$ and enumerate the sets $J''r$ in $J\tau$. Compute each derived subgroup by closing the generator commutators under conjugation, retaining a new generator only on strict enlargement. There are at most $\log(s!)$ enlargements. Use [words](2_tables.md#6_auxiliary/2_tables::lem::words) for subgroup calculations and representatives.

   Test one $r$ per set. If $r_0$ passes, the entry is $B r_0$, with $B$ generated by $J''$ and all $r r_0^{-1}$ for passing representatives $r$. Each generator passes the source test, and the coset contains all passing sets. Unreachable destinations and entries with no pass are empty.

   There are at most $uw^2$ pairs. At each circuit gate store one representative per leaf and use the moved leaf for the next factor. The coset laws absorb all changes of representative. The total cost, including [tables](2_tables.md#6_auxiliary/2_tables::lem::tables) on the original $s$ letters, is as stated. $\blacksquare$

---

<a id="6_auxiliary/12_subfields::thm::subfields"></a>`thm::subfields` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Theorem (Subfield reduction).**

In deterministic $2^{O(s)}N^{O(1)}$ bit operations without recursive comparisons one can reject, return a proper containing coset of labels, give a full relaxation, or retain a transitive family of permutation-indexed cosets with proper $K_i$-algebras. The last alternative keeps the original centers and their dimensions, has at most $w^2$ leaves per center and retains every genuine source and target solution with its actual center maps.

**Proof.**

1. **Fullness.** Apply [form](#6_auxiliary/12_subfields::lem::form). Proper spans already give the last alternative. Otherwise test every same-center ordered pair at the identity to the target and at each source generator. If any test fails, solve [pair_closure](#6_auxiliary/12_subfields::lem::pair_closure) on its orbit. A failed target test excludes the identity. A failed source generator cannot coexist with all target labels, since its target pass followed by the inverse identity target pass at the destination would give the missing source pass. Thus the table rejects or gives a proper containing coset. Every original solution satisfies the entire table.

2. **Passing pairs.** If all tests pass, composition supplies pair witnesses on every word. If at each center the source algebras coincide, the cosets for a fixed word are pairwise intersecting cosets of a single unit group. They coincide. Take one witness per center for each generator and for the identity to the target. The original kernels and these witnesses give a full relaxation on words, including the simultaneous scalars.

   Otherwise take one pair with $C_z\ne C_y$ and keep its orbit. Intersect the two cosets at each pair, using their computed common witness as representative. At the destination pair $(z^h,y^h)$ a common target witness $W$ for the identity can replace both $V_{z^h}$ and $V_{y^h}$ in the leaf cosets. Thus the target intersection is the source intersection multiplied on the right by $W$. The source kernel is $(C_z\cap C_y)^\times$ by inverse closure. Conjugation transports the intersections, and all defects belong to these unit groups. Both algebras have dimension $p^2$ over the same scalar subfield $K_{0,i}$ even in different bases. Thus
   $$
     \dim_{K_i} K_i(C_z\cap C_y)
     \le \dim_{K_{0,i}}(C_z\cap C_y)<p^2 .
   $$
   Enlarge the intersections to these proper spans as in [form](#6_auxiliary/12_subfields::lem::form). This absorbs every simultaneous scalar and gives permutation-indexed cosets. The orbit projects onto all centers. Putting an original map at each pair over its center retains that map, without asserting that arbitrary pair witnesses agree. $\blacksquare$
