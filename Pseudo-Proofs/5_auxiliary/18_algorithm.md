---
namespace: 5_auxiliary/18_algorithm
imports:
  - ../1_groups/1_presentations.md
  - ../4_positions/4_ordinary.md
  - 14_components.md
  - 16_restriction.md
  - 17_recursion.md
  - 1_forest.md
  - 2_tables.md
---

# The auxiliary subspace algorithm

The bound depends exponentially on the number of letters of a permutation cover. It is polynomial in every explicit matrix dimension, even with two independent unit corrections on vectors or one common correction on an ordered list of subspaces.

## Vector transport

<a id="5_auxiliary/18_algorithm::thm::vectors"></a>`thm::vectors` << [5_auxiliary/2_tables::def::pair](2_tables.md#5_auxiliary/2_tables::def::pair)

**Theorem (Two commuting corrections).**

Let $H\le S_s$ act projectively on a finite-dimensional space over a finite field by generator lifts commuting with two unital algebras $A,B$ which commute elementwise with each other. The entire set
$$
              \{h\in H:x\rho(h)ab=y
                       \text{ for some }a\in A^\times,\ b\in B^\times\}
$$
can be found as the empty set or a right coset in deterministic time $2^{O(s)}N^{O(1)}$. For any specified successful label with a chosen lift, correcting units are recoverable in polynomial time.

**Proof.**

1. **Checking the recursive cases.** Use [restrict](16_restriction.md#5_auxiliary/16_restriction::thm::restrict) and [requests](14_components.md#5_auxiliary/14_components::def::requests). The single restriction is on the same normalized group with strictly smaller dimension and ends its parent restriction. A failed orbit of size $t\ge2$ uses at most $t^2$ translated entries of dimension at most $m/\sqrt t$ after conversion.

   The conversion applies on every normalized subgroup since [forest](1_forest.md#5_auxiliary/1_forest::thm::forest) supplies the alternating series. Each entry is an empty set or a coset by the comparison laws. The other same-letter alternative uses $b^3$ exact requests of dimension at most $m/b^{1/16}$. These two alternatives meet the same-letter condition of [contract](17_recursion.md#5_auxiliary/17_recursion::def::contract).

   Specifically, set $b=t$ in the orbit case. Then $t^2\le b^3$ and $m/\sqrt t\le m/b^{1/16}$. Each entry is converted only after the current forest has normalized the relevant subgroup. Any cost of enumerating its normalized translates is accounted for by that forest. It is unnecessary to assume an alternating series for an arbitrary pair stabilizer.

2. **Degree changes and output.** All remaining requests have degree at most $3s/4$, including the terminating side restriction on at most $2s/3$ letters. Their number and dimension growth are at most $2^{cs}$ for a sufficiently large absolute $c$. The storage and local work bounds of [restrict](16_restriction.md#5_auxiliary/16_restriction::thm::restrict) complete the contract. Apply [recursion](17_recursion.md#5_auxiliary/17_recursion::thm::recursion). Recover a lift by [words](2_tables.md#5_auxiliary/2_tables::lem::words) and the units by [specified](2_tables.md#5_auxiliary/2_tables::lem::specified). Any scalar change of the chosen lift can be absorbed in the first correction. $\blacksquare$

---

## One shared unit on subspaces

<a id="5_auxiliary/18_algorithm::thm::auxiliary"></a>`thm::auxiliary` << [4_positions/4_ordinary::def::tasks](../4_positions/4_ordinary.md#4_positions/4_ordinary::def::tasks), [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation)

**Theorem (Uniform auxiliary transport).**

Let a section $H$ of a permutation group on $s$ letters act projectively on an explicit finite-dimensional $F$-space $V$. Let $C\le\operatorname{End}_F(V)$ be any unital algebra commuting with the lifts. For ordered lists of subspaces $U_i,U'_i$, the entire set
$$
           \{h\in H:\text{there exists }c\in C^\times
                   \text{ with } U_i\rho(h)c=U'_i\text{ for all }i\}
$$
is computable as the empty set or a right coset in deterministic bit time
$$
                             2^{O(s)}N^{O(1)} .
$$
A positive answer supplies a common correcting unit for the representative. The constant exponent on $N$ is independent of $s$, all ranks, the field degrees and the algebra. The characteristic is included by value as in [tasks](../4_positions/4_ordinary.md#4_positions/4_ordinary::def::tasks).

**Proof.**

1. **A single subspace.** Work on the permutation cover of the section. Reject mismatched lengths or unequal corresponding dimensions. For equal lengths form the direct sums of the listed subspaces in separate copies of $V$, with the same lift and the same coefficient acting on every copy. The block diagonal coefficient algebra is the image of $C$. Restriction to each summand shows that matching these sums is exactly simultaneous transport. Empty lists and zero total rank accept every label with the identity unit.

   For two entries the construction is $(U_1\oplus U_2)\operatorname{diag}(\rho(h)c,\rho(h)c)$. Its projection to the first copy is $U_1\rho(h)c$ and its projection to the second is $U_2\rho(h)c$. Equality to the target direct sum implies both desired equalities. Using the diagonal image of $C$ forces the same $c$ even if $U_1=U_2$ or if the two spaces intersect in their original coordinates.

2. **Two corrections on a matrix.** Write $r>0$ for the common total rank and $m$ for the dimension of the enlarged space. Take ordered row bases $X,Y$ of the direct sums. The space of $r$-by-$m$ matrices carries the projective action by right multiplication, with the same scalar discrepancy. The two algebras are all left multiplications on the row index and the diagonal right coefficient algebra. The former uses opposite multiplication. Both commute with the action and with each other. Their actions are faithful, as is seen by testing matrices with one nonzero entry.

   If $D_L$ denotes left multiplication by $L$ as a right-acting operator, then $X D_L D_{L'}=L'L X=X D_{L'L}$. This is the opposite algebra law. Right multiplication by a fixed matrix commutes with each $D_L$ by associativity. Thus the two-unit theorem applies with independent changes of row basis and the one shared coefficient on the right.

   With the diagonal matrices denoted by the original symbols, the equation is
   $$
                          L X\rho(h)c=Y,\qquad
                         L\in\operatorname{GL}_r(F),\quad c\in C^\times .
   $$
   This is equivalent to equality of the two subspaces since any two bases of one space differ by an invertible row change. Apply [vectors](#5_auxiliary/18_algorithm::thm::vectors) for the label coset. For its chosen representative $h$, recover a common unit directly by [transport](2_tables.md#5_auxiliary/2_tables::lem::transport) on the two lists $U_i\rho(h)$ and $U'_i$. The dimension $rm\le m^2$ and the explicit lengths grow by a fixed polynomial only once.

3. **Returning to the section.** The denominator acts by scalar matrices and therefore preserves every subspace. The cover answer is saturated under the denominator. Return its image by [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps). A chosen lift of the representative still works with the recovered unit because the extra scalar does not change the image subspaces. $\blacksquare$

---

<a id="5_auxiliary/18_algorithm::cor::ordinary"></a>`cor::ordinary` << [4_positions/4_ordinary::def::tasks](../4_positions/4_ordinary.md#4_positions/4_ordinary::def::tasks)

**Corollary (Ordinary transport).**

Ordinary transport of an ordered list under a projective action of a permutation section on $s$ letters has deterministic bit cost $2^{O(s)}N^{O(1)}$.

**Proof.**

Take the scalar algebra in [auxiliary](#5_auxiliary/18_algorithm::thm::auxiliary). Its units fix every subspace, so the projected answer is unchanged. $\blacksquare$
