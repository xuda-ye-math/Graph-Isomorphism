---
namespace: 6_auxiliary/18_algorithm
imports:
  - ../2_groups/1_presentations.md
  - ../5_positions/4_ordinary.md
  - 1_forest.md
  - 2_tables.md
  - 14_components.md
  - 16_restriction.md
  - 17_recursion.md
---

# The auxiliary subspace algorithm

The bound depends exponentially on the number of letters of a permutation cover. It is polynomial in every explicit matrix dimension, even with two independent unit corrections on vectors or one common correction on an ordered list of subspaces.

## Vector transport

<a id="6_auxiliary/18_algorithm::thm::vectors"></a>`thm::vectors` << [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair)

**Theorem (Two commuting corrections).**

Let $H\le S_s$ act projectively on a finite-dimensional space over a finite field by generator lifts commuting with two unital algebras $A,B$ which commute elementwise with each other. The entire set
$$
              \{h\in H:x\rho(h)ab=y
                       \text{ for some }a\in A^\times,\ b\in B^\times\}
$$
can be found as the empty set or a right coset in deterministic time $2^{O(s)}N^{O(1)}$. For any specified successful label with a chosen lift, correcting units are recoverable in polynomial time.

**Proof.**

1. **Checking the recursive cases.** Use [restrict](16_restriction.md#6_auxiliary/16_restriction::thm::restrict) and [requests](14_components.md#6_auxiliary/14_components::def::requests). The single restriction is on the same normalized group with strictly smaller dimension and ends its parent restriction. A failed orbit of size $t\ge2$ uses at most $t^2$ translated entries of dimension at most $m/\sqrt t$ after conversion.

   The conversion applies on every normalized subgroup since [forest](1_forest.md#6_auxiliary/1_forest::thm::forest) supplies the alternating series. Each entry is an empty set or a coset by the comparison laws. The other same-letter alternative uses $b^3$ exact requests of dimension at most $m/b^{1/16}$. These two alternatives meet the same-letter condition of [contract](17_recursion.md#6_auxiliary/17_recursion::def::contract).

   Specifically, set $b=t$ in the orbit case. Then $t^2\le b^3$ and $m/\sqrt t\le m/b^{1/16}$. Each entry is converted only after the current forest has normalized the relevant subgroup. Any cost of enumerating its normalized translates is accounted for by that forest. It is unnecessary to assume an alternating series for an arbitrary pair stabilizer.

2. **Degree changes and output.** All remaining requests have degree at most $3s/4$, including the terminating side restriction on at most $2s/3$ letters. Their number and dimension growth are at most $2^{cs}$ for a sufficiently large absolute $c$. The storage and local work bounds of [restrict](16_restriction.md#6_auxiliary/16_restriction::thm::restrict) complete the contract. Apply [recursion](17_recursion.md#6_auxiliary/17_recursion::thm::recursion). Recover a lift by [words](2_tables.md#6_auxiliary/2_tables::lem::words) and the units by [specified](2_tables.md#6_auxiliary/2_tables::lem::specified). Any scalar change of the chosen lift can be absorbed in the first correction. $\blacksquare$

---

## One shared unit on subspaces

<a id="6_auxiliary/18_algorithm::lem::span"></a>`lem::span` << [5_positions/4_ordinary::def::tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair)

**Lemma (One subspace with a correcting unit).**
Let $H\le S_s$ act projectively on $V=F^m$. Let $C$ be a unital matrix algebra commuting with the lifts. For two subspaces $U,U'$ of $V$ one can compute
$$
                    \{h\in H: U\rho(h)c=U'\text{ for some }c\in C^\times\}
$$
as the empty set or a full right coset in $2^{O(s)}N^{O(1)}$ bit operations. Here $N$ includes the characteristic by value. A positive answer supplies a correcting unit for the returned representative.

**Proof.**

Reject unequal ranks. For rank zero return $H$ with the identity unit. Otherwise take row bases $X,Y$ of common rank $r$. Equal row spaces are equivalent to the equation
$$
                 L X\rho(h)c=Y,\qquad L\in\operatorname{GL}_r(F),\quad c\in C^\times.
$$
On the space of $r$-by-$m$ matrices use the projective right action $X\mapsto X\rho(h)$. Left multiplication by all $r$-by-$r$ matrices and right multiplication by $C$ give commuting algebras which also commute with the lifts. Left multiplication uses the opposite product since applying $L$ then $L'$ gives $L'L X$. Both representations are faithful, as can be seen on matrices with just one nonzero entry. Their units are precisely the changes of basis and the required corrections.

Apply [vectors](#6_auxiliary/18_algorithm::thm::vectors). For the chosen successful permutation evaluate a lift and recover the two units by [specified](2_tables.md#6_auxiliary/2_tables::lem::specified). The matrix of the right coefficient is read off by testing the basis rows. The new dimension $rm\le m^2$ costs only a fixed polynomial. Changing the lift by a scalar leaves the subspace equality unchanged. $\blacksquare$

---

<a id="6_auxiliary/18_algorithm::thm::auxiliary"></a>`thm::auxiliary` << [5_positions/4_ordinary::def::tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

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
A positive answer supplies a common correcting unit for the representative. The constant exponent on $N$ is independent of $s$, all ranks, the field degrees and the algebra. The characteristic is included by value as in [tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks).

**Proof.**

Work on the permutation cover. Reject mismatched lengths or unequal corresponding dimensions. Empty lists impose no condition. For $k>0$ entries use a direct sum of $k$ copies of $V$ and the diagonal images of the lifts and of $C$. For this action,
$$
  \left(\bigoplus_i U_i\right)\operatorname{diag}(\rho(h)c,\ldots,\rho(h)c)
  =\bigoplus_i U'_i
  \quad\Longleftrightarrow\quad
  U_i\rho(h)c=U'_i\quad\text{for every }i .
$$
Projection to each copy proves the forward implication. The diagonal algebra forces the **same** unit in all copies. Apply [span](#6_auxiliary/18_algorithm::lem::span) once. The new space has dimension $k\dim_F V$, polynomial in the explicit input size.

The denominator acts by scalars, so the answer contains the full fiber of each successful label. Project the coset by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). The returned diagonal unit gives the common correction in its first block. $\blacksquare$

---

<a id="6_auxiliary/18_algorithm::cor::ordinary"></a>`cor::ordinary` << [5_positions/4_ordinary::def::tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks)

**Corollary (Ordinary transport).**

Ordinary transport of an ordered list under a projective action of a permutation section on $s$ letters has deterministic bit cost $2^{O(s)}N^{O(1)}$.

**Proof.**

Take the scalar algebra in [auxiliary](#6_auxiliary/18_algorithm::thm::auxiliary). Its units fix every subspace, so the projected answer is unchanged. $\blacksquare$
