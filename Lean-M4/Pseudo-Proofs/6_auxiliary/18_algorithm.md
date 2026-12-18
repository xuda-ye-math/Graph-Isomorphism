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

   To record the conversion as its own terminating restriction, use the following equivalent integer accounting. Charge an ordinary problem of dimension $M$ over the initial field by $8M$. For an orbit entry take a common integral upper bound $r$ on the converted dimension with $t r^2\le M^2$, for example $\lfloor M/\sqrt t\rfloor$. If $r=0$ answer locally. Otherwise put
   $$
              w=\lfloor\sqrt{Mr}\rfloor,\qquad D=8w+1 .
   $$
   Charge the entry by $D$ until its conversion. Since $r\le w$, the converted request has charge at most $8r<D$. Also $M<(w+1)^2$, so an entry can retain data polynomial in the parent dimension. The inequality $t w^4\le M^2 t r^2\le M^4$ gives
   $$
          tD^{16}\le t(9w)^{16}
          \le (9^{16}/t^3)M^{16}
          \le (8M)^{16}.
   $$
   The last inequality uses $t\ge2$ and $9^{16}\le8^{19}$. Thus the same-letter test still holds with $b=t$. Replacing ordinary dimensions by eight times their values leaves the other comparisons unchanged. This accounts for the conversion without a new normalization or an extra factor in the recursion.

2. **Degree changes and output.** All remaining requests have degree at most $3s/4$, including the terminating side restriction on at most $2s/3$ letters. Their number and dimension growth are at most $2^{cs}$ for a sufficiently large absolute $c$. The storage and local work bounds of [restrict](16_restriction.md#6_auxiliary/16_restriction::thm::restrict) complete the contract. Apply [recursion](17_recursion.md#6_auxiliary/17_recursion::thm::recursion). Recover a lift by [words](2_tables.md#6_auxiliary/2_tables::lem::words) and the units by [specified](2_tables.md#6_auxiliary/2_tables::lem::specified). Any scalar change of the chosen lift can be absorbed in the first correction. $\blacksquare$

---

## One shared unit on subspaces

<a id="6_auxiliary/18_algorithm::lem::span"></a>`lem::span` << [5_positions/4_ordinary::def::tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair)

**Lemma (One subspace with a correcting unit).**
Let the permutation group $H\le S_s$ act projectively on $V=F^m$ over an explicit finite field $F$. Supply permutation generators and their lifts, field coordinates, an algebra basis and bases of the two subspaces. Let $C$ be a unital matrix algebra commuting with the lifts. For two subspaces $U,U'$ of $V$ one can compute
$$
                    \{h\in H: U\rho(h)c=U'\text{ for some }c\in C^\times\}
$$
as the empty set or a full right coset in $2^{O(s)}N^{O(1)}$ bit operations. Here $N$ includes the characteristic by value. A positive answer supplies compressed generators, a representative and a correcting unit for that representative. The procedure has no external requests.

**Proof.**

Reject unequal ranks since both transformations are invertible. For common rank zero return $H$ with the identity unit. When $s=0$ and the rank is positive, test the only label, the identity, by [transport](2_tables.md#6_auxiliary/2_tables::lem::transport) and return it with its unit or report failure. In the remaining case take row bases $X,Y$ of common rank $r$. Equal row spaces are equivalent to the equation
$$
                 L X\rho(h)c=Y,\qquad L\in\operatorname{GL}_r(F),\quad c\in C^\times.
$$
On the space of $r$-by-$m$ matrices use the projective right action $X\mapsto X\rho(h)$. Left multiplication by all $r$-by-$r$ matrices and right multiplication by $C$ give commuting algebras which also commute with the lifts. Left multiplication uses the opposite product since applying $L$ then $L'$ gives $L'L X$. Both representations are faithful, as can be seen on matrices with just one nonzero entry. Their units are precisely the changes of basis and the required corrections.

Equivalently, use two square projections $P_U,P_{U'}$ with the prescribed images, obtained by extending each basis to a basis of $V$. Their common ambient dimension in $\operatorname{End}_F(V)$ is $m^2$, independent of the rank. Fix $h,c$ and let $T$ be $P_U$ followed by $\rho(h)c$. The condition is $\operatorname{im}T=\operatorname{im}P_{U'}$. It is equivalent to having an invertible change of input $R$ with $T(Rv)=P_{U'}(v)$ for every $v$.

To construct $R$, choose a common image basis, take preimages under the two maps, and extend each preimage list by a basis of the corresponding kernel. The map from the second resulting basis to the first is the required $R$. The reverse implication follows from surjectivity of $R$. In particular the same coefficient $c$ works in both formulations.

Apply [vectors](#6_auxiliary/18_algorithm::thm::vectors). After compressing the solution coset, evaluate a lift for its returned representative and recover the two units by [specified](2_tables.md#6_auxiliary/2_tables::lem::specified). The matrix of the right coefficient is read off by testing the basis rows. In either formulation the new dimension is at most $m^2$ and costs only a fixed polynomial, including the construction of both matrix bases. Changing the lift by a scalar leaves the subspace equality unchanged.

If the original coefficient algebra is given by structure constants and a possibly nonfaithful action, first use the matrix image. Units surject onto image units by [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). For the final permutation either lift the recovered image unit by that construction or repeat the subspace comparison with the regular summand of [transport](2_tables.md#6_auxiliary/2_tables::lem::transport) to obtain a unit in the original coordinates. Merely picking any preimage of an invertible matrix could give a nonunit. Include this test, generator compression and writing the answer in the polynomial work. $\blacksquare$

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
