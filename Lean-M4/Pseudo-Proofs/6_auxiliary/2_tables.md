---
namespace: 6_auxiliary/2_tables
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/1_fields.md
  - ../4_tables/1_labels.md
  - ../5_positions/2_lifts.md
  - ../5_positions/4_ordinary.md
---

# Small permutation domains and algebra operations

A large list of constraints may carry an action of a group specified on far fewer letters. We pay the exponential cost on the faithful letters. The explicit input length $N$ includes every displayed dimension, the degree of each permutation domain, all generator lists, finite field data and the characteristic by value, as in [field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data). This convention includes a space on which the generating list is empty.

## Tables and words

<a id="6_auxiliary/2_tables::lem::tables"></a>`lem::tables` << [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (A table on an additional action).**

Given $H\le S_s$ by generators, on $s\ge1$ letters, solve any compatible table on an explicit additional $H$-set in deterministic $2^{O(s)}N^{O(1)}$ bit operations. Intersections of permutation cosets on these letters and transport of marked subsets in any additional action have the same bound.

**Proof.**

1. **Intersection.** Use [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer) on $s$ positions with trivial local groups. No group order is charged for an individual position. The equality tests take place in the two copies of the original permutation group. All resulting subgroups are compressed on that domain by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift).

2. **Rows.** For one row orbit use [orbit](../4_tables/1_labels.md#4_tables/1_labels::cor::orbit) with the faithful domain equal to the $s$ letters. In that proof the labels are cosets of a row stabilizer and their restrictions. With one natural cluster the splitting weight is at most $3s$.

   For an orbit of $t$ rows the cubed row-count argument of [natural](../4_tables/1_labels.md#4_tables/1_labels::lem::natural) bounds both the number of subproblems and the length of every table by $2^{O(s)}(t+1)^{O(1)}$. The entries always refer back to a subgroup on the original letters, even if there are many more rows than letters. Inserting the intersection algorithm at each request preserves the bound, since this is a sum of costs.

3. **Combining.** Intersect the full answers on the separate orbits. Return $H$ for an empty row set. To transport markings, retain the whole row transporter when the markings match and the empty entry otherwise. This gives the required ternary closure. $\blacksquare$

---

<a id="6_auxiliary/2_tables::lem::words"></a>`lem::words` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (Word representatives).**

On $s$ letters one can compress a permutation group, evaluate any word on an additional explicit action, take the kernel there and lift elements of the induced action in polynomial time in the two explicit domains and the input lists. A computed representative can be kept as a straight-line circuit. If the additional action is on a set of words modulo a specified equivalence, the algorithm only needs a canonical representation for each object on the visited orbit and the action on those representations.

**Proof.**

Use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) and [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) on the disjoint union, with the points of the additional domain first. The pointwise stabilizer of these points gives the kernel. Lifting products through the stabilizer chain requires one multiplication gate per group product and an inverse gate for each inversion. Repeated subexpressions are shared. Use orbit search for objects given by their canonical encodings and insert a Schreier generator for every transition. With equality tests alone one may compare all pairs of visited encodings, which is still polynomial in the orbit size.

For a projective lift, evaluating a circuit gives a lift of the indicated word. The calculation makes no promise that two words for the same permutation give equal matrices. One can compare projected images when the ambiguity has been explicitly absorbed by a unit group. $\blacksquare$

---

## The recursive problem

<a id="6_auxiliary/2_tables::def::pair"></a>`def::pair` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Definition (Two unit corrections).**

A vector instance consists of a subgroup $H\le S_s$, an explicit $m$-dimensional $F$-space $V$, two vectors $x,y$ and generator lifts of a projective right action $\rho$ of $H$ on $V$. Products of the lifts agree with the prescribed action up to a scalar in $F^\times$. Two unital subalgebras $A,B\le\operatorname{End}_F(V)$ commute elementwise with one another and with the lifts. We seek
$$
     \mathcal T(x,y)=\{h\in H:x\rho(h)ab=y
                      \text{ for some }a\in A^\times,\ b\in B^\times\}.
$$
The exact output is empty or a full right coset with generators and one representative. A restriction may certify emptiness, certify success of every label, or give one coset of a proper subgroup containing all solutions. A restriction is called non-full in the first and third cases.

A proper containing coset gives a necessary condition. It can include unsuccessful labels. Thus at a restriction step it suffices to find a simpler problem with a non-full answer containing every solution. After the restriction one must still solve the original equations on that coset. This distinction is also why the tests below check whether **all** labels pass.

Multiplication of lifts and corrections composes transitions, since a scalar discrepancy can be absorbed by $A^\times$. Inversion reverses them. Thus $\mathcal T(x,y)$, if nonempty, is $\mathcal T(x,x)$ times any one solution. This also holds after restricting to a subgroup. On $K t$ work with $K$ and target $y\rho(t)^{-1}$, then multiply by $t$ on the right. Keep scalar choices throughout any fixed word computation.

---

<a id="6_auxiliary/2_tables::lem::specified"></a>`lem::specified` << [def::pair](#6_auxiliary/2_tables::def::pair)

**Lemma (Specified label and the full test).**

For a fixed label with a chosen lift one can decide the two-unit equation and recover both units in polynomial time. One can also decide if all labels succeed without searching the group.

**Proof.**

Put $z=x\rho(h)$. By [units](../5_positions/2_lifts.md#5_positions/2_lifts::lem::units) the condition is equivalent to
$$
                         (zB)a=yB
                     \quad\text{for some }a\in A^\times .
$$
Indeed $A$ commutes with $B$, so $(zB)a=(za)B$. By [units](../5_positions/2_lifts.md#5_positions/2_lifts::lem::units) equal cyclic $B$-modules mean that $za$ and $y$ differ by a $B$-unit. Find $a$ by [unit_test](../5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test) with a one-dimensional second tensor factor. For $b$, compare the lines through $(za,1)$ and $(y,1)$ in $V\oplus F$ using the algebra $B\times F$. The extra coordinate converts an unspecified line scalar into a known correction. If $(b_0,\lambda)$ succeeds, then

$$
               (za b_0,\lambda)=\lambda(y,1),\qquad
               za(\lambda^{-1}b_0)=y.
$$

Take $b=\lambda^{-1}b_0$. The tests are polynomial by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost).

Test the identity from $x$ to $y$ and each generator from $x$ to itself. If they all pass, compose the transitions, using inverses as needed. Conversely full success contains the identity transition and gives each source transition by composing with its inverse. In dimension zero, or for two zero vectors, accept directly. If exactly one vector is zero reject. $\blacksquare$

---

<a id="6_auxiliary/2_tables::lem::lift"></a>`lem::lift` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Lifting a unit through explicit coordinates).**

For a surjective unital algebra map $f:D\to E$ and $e\in E^\times$ one can construct a unit in its preimage in polynomial time. The statement also applies to anti-homomorphisms after replacing one algebra by its opposite. Given an explicit tuple algebra, units project onto the units of every projected image algebra.

**Proof.**

Solve $f(a)=e$ by linear equations and put $I=\ker f$. Since $aD+I=D$, the construction of [units](../5_positions/2_lifts.md#5_positions/2_lifts::lem::units) applies. More explicitly, compute the radical $J$ of $D$ and the matrix blocks of $D/J$ by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). The image of $I$ is a two-sided ideal, hence a product of whole blocks.

The image of $a$ is invertible on every remaining block because $aD+I=D$. Correct the other blocks to their identities by one linear solve in $I$. Invertibility modulo the nilpotent radical implies invertibility in $D$ by a finite geometric series. A coordinate projection is onto its image by definition. $\blacksquare$

---

<a id="6_auxiliary/2_tables::lem::transport"></a>`lem::transport` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Several simultaneous subspace conditions).**

Let $C$ be a unital algebra acting on finitely many spaces. For ordered lists of subspaces $U_j,U'_j$ in those respective spaces, one can decide whether one $c\in C^\times$ maps each $U_j$ onto $U'_j$, find such a $c$ when it exists, and compute the source stabilizer as the unit group of an explicit subalgebra. All operations take polynomial time.

**Proof.**

Take the direct sum of separate copies, adding the right regular module of $C$ and using the zero subspace there. The action is faithful. It is block diagonal with the same coefficient in each copy. Apply [unit_test](../5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test) to the sums. The endomorphisms from $C$ preserving each source subspace by inclusion form a unital algebra given by linear equations. Every invertible such endomorphism preserves those subspaces onto themselves and has its inverse in the algebra. Every comparison is a source unit followed by one witness, by composition. $\blacksquare$

To recover the coefficient itself, read the action on the regular summand at $1_C$. This summand also ensures that a unit in the represented algebra is a unit of $C$ even if none of the original actions is faithful. Using a separate freely chosen coefficient in each copy would solve a different problem.

---

<a id="6_auxiliary/2_tables::lem::refresh"></a>`lem::refresh` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Explicit coordinates over extensions).**

Suppose each extension in a computation is given by scalar data over the preceding field. A current field of absolute degree $e$ and characteristic $p$ may be stored in fresh prime-field coordinates and converted to a power basis with work polynomial in $e,p$ and the current data. During a single recursive step this can be done without storing the earlier tower.

**Proof.**

Expand a basis over the preceding field against its prime-field basis and compute the multiplication table on products. For a power basis, factor $e$ by trial division. For each maximal prime power $a=\ell^v$ dividing $e$, take a vector fixed by the $a$-th iterate of the $p$-Frobenius but not by the $(a/\ell)$-th iterate. The fixed spaces have respective dimensions $a$ and $a/\ell$ over the prime field, so linear equations suffice.

The chosen element has Frobenius orbit length $a$. In the sum of the chosen elements, the $(e/\ell)$-th iterate fixes every summand except the one for $\ell$. Each proper divisor of $e$ divides some $e/\ell$, so the sum has orbit length $e$ and generates the field. Use the prime field directly when $e=1$. Computing successive powers and changing bases by linear algebra prove the bound. $\blacksquare$
