---
namespace: 7_vectors/5_entries
imports:
  - ../1_model/1_target.md
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../3_algebra/2_solvable.md
  - ../4_tables/4_match.md
  - ../5_positions/4_ordinary.md
  - ../6_auxiliary/18_algorithm.md
  - ../6_auxiliary/19_light.md
  - ../6_auxiliary/20_scalar.md
  - 1_slots.md
  - 3_coordinates.md
  - 4_sources.md
---

# Ordinary vector transport and its degree bounds

Each homogeneous leaf uses one table on the original group. The first two algorithms use the same coordinates and differ in the cost of comparing a subspace up to a unit. The last refines the coordinates so that all heavy linear positions have the characteristic of the module. We count the rows independently of the number of local attempts at an entry.

<a id="7_vectors/5_entries::def::oracle"></a>`def::oracle` << [7_vectors/1_slots::def::transport_data](1_slots.md#7_vectors/1_slots::def::transport_data), [7_vectors/4_sources::def::source](4_sources.md#7_vectors/4_sources::def::source), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Definition (Ordinary transport with exponent $\mathsf F(d)$).**
Let $H$ be a section of $G\in\widehat\Gamma_d$ and let $V$ be a genuine simple $\mathbb F_p H$-module. Its inflation is obtained from a single permutation source as in [source](4_sources.md#7_vectors/4_sources::def::source) on $a\le(\mathfrak q_d N)^{O(1)}$ points. We need this origin for the estimate. The algorithm receives the acting generators and their matrices and need not construct the source. For $x,y\in V$ return all $h\in H$ with $x\rho(h)=y$, as an empty answer or a compressed right coset on the given cover.

Write $u=\dim_{\mathbb F_p} V$. The allowed local work is $2^{O(\mathsf F(d))}N^{O(1)}$ with the choice of string bound in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). The external questions are compatible tables in sections of the original $G$. Their number and the number of rows in any one table are bounded by $(u+2)^{O(1)}$. Each entire table has length $(\mathfrak q_d N)^{O(1)}$.

All constants are uniform for a fixed implementation and a fixed polynomial bound on the source degree. A larger presenting kernel imposes no further composition restriction. The input size still includes the entire presentation.

---

## The computation inside a table entry

<a id="7_vectors/5_entries::prop::entries"></a>`prop::entries` << [def::oracle](#7_vectors/5_entries::def::oracle), [7_vectors/3_coordinates::def::leaf](3_coordinates.md#7_vectors/3_coordinates::def::leaf), [7_vectors/4_sources::def::weight](4_sources.md#7_vectors/4_sources::def::weight), [6_auxiliary/19_light::def::widths](../6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths)

**Proposition (Two bounds from one subspace comparison).**
Suppose the single-subspace algorithm in [widths](../6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths) has exponent $L(t)$ on $t$ letters. At a homogeneous leaf of dimension $m$ retaining the source of [oracle](#7_vectors/5_entries::def::oracle), each exact coordinate entry of the fourth-power table can be computed without external requests in
$$
                            2^{O(L(d))}N^{O(1)}
$$
bit operations. The same assertion holds for both choices of $L$.

**Proof.**

1. **Return to one label.** Use [labels](3_coordinates.md#7_vectors/3_coordinates::lem::labels). Choose an actual transporter $h$ with $\alpha^h=\gamma$ or reject. In the source space $W_\alpha$ compare
   $$
             z=\pi_\alpha(x^{\otimes4}),\qquad
             z'=\pi_\gamma(y^{\otimes4})D_{\alpha,h}^{-1}.
   $$
   The map $D_{\alpha,h}$ is genuine. Thus all answers have the form $gh$, with $g\in H_\alpha$ taking $z$ to $z'$. If the two coordinates vanish return $H_\alpha h$. If just one vanishes, reject.

2. **One line at a time.** For nonzero $z,z'$ the line condition factors through $A_\alpha$ by [formal](3_coordinates.md#7_vectors/3_coordinates::lem::formal). Take the subgroup $A_\alpha^0$ in [initial](3_coordinates.md#7_vectors/3_coordinates::prop::initial). In a right coset $A_\alpha^0 t$ move the target line back by $t^{-1}$ using any representative of its projective matrix. Solve [mixed](../6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed) with the scalar algebra on $W_\alpha$, using the actual subgroup $A_\alpha^0$ inside the ambient group $P_\alpha^0$. The scalar algebra gives exactly the line condition, though general correcting algebras can occur during the computation.

3. **The first scalar.** Restore each $t$ and merge by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Pull the entire line answer back to $H_\alpha$ by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). In particular include the kernel on the formal group, since some of its elements can act on vectors by nonidentity scalars. Apply [line](../3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line) to this coset in the genuine action $D_{\alpha,g}$ for $g\in H_\alpha$. This gives vector equality in this coordinate. Append $h$ on the right and compress.

4. **Replacing the local parameter.** The number of cosets tried is at most $m^{198}$, with $m$ polynomial in $N$ by [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost). Each explicit record has size $(\mathfrak q_d N)^{O(1)}$. The degree parameter for the mixed algorithm is
   $$
                u=\max(d,\lceil\sqrt{\lceil\log m\rceil}\rceil).
   $$
   By [initial](3_coordinates.md#7_vectors/3_coordinates::prop::initial) the position domain has size at most $u^{10}$, the local log orders are at most $10^5 r_u^2$ and the position image lies in $\Gamma_u$. By [width_sum](4_sources.md#7_vectors/4_sources::lem::width_sum) the sum of the binary lengths is $\omega=O(r_d^2+\log N)$. If $u>d$, then $u^2=O(1+\log m)$ and $L(u)=O(u^2)$ for both choices. Consequently
   $$
      \omega+L(u)=O\bigl(L(d)+\log N\bigr),\qquad
      m^{198}2^{O(\omega+L(u))}(\mathfrak q_d N)^{O(1)}
                                      =2^{O(L(d))}N^{O(1)} .
   $$
   The last equality of cost bounds uses $r_d^2=O(L(d))$ by [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb). Only the compressed answer on the original cover leaves the entry. $\blacksquare$

---

<a id="7_vectors/5_entries::prop::mixed"></a>`prop::mixed` << [def::oracle](#7_vectors/5_entries::def::oracle), [7_vectors/3_coordinates::def::leaf](3_coordinates.md#7_vectors/3_coordinates::def::leaf), [7_vectors/4_sources::def::linear_weight](4_sources.md#7_vectors/4_sources::def::linear_weight), [6_auxiliary/20_scalar::def::linear_mixed](../6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::linear_mixed), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Proposition (Refined entries at squared logarithmic cost).**
Under the source bound of [oracle](#7_vectors/5_entries::def::oracle), at a homogeneous leaf of dimension $m$ the family of [refined](3_coordinates.md#7_vectors/3_coordinates::lem::refined) has $(m+2)^{O(1)}$ labels. Each exact coordinate entry takes $2^{O(r_d^2)}N^{O(1)}$ bit operations without external requests.

**Proof.**
Use [coordinate](3_coordinates.md#7_vectors/3_coordinates::lem::coordinate). By [reduce](3_coordinates.md#7_vectors/3_coordinates::prop::reduce) each call of [scalar](../6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::thm::scalar) has input length $(\mathfrak q_d N)^{O(1)}$, and only the inverse image of the actual restricted subgroup is used. The search for the preliminary cosets is local. After factoring out a fixed polynomial in $\mathfrak q_d N$, the logarithm of the remaining cost per entry, including the construction of the coordinates, is at most
$$
       O\bigl(\log(m+2)+\Sigma+\log[A_\alpha:A_\alpha^1]
                             +W+u_\star+\mathfrak r^2\bigr).
$$
By [cost](4_sources.md#7_vectors/4_sources::thm::cost) and [weights](4_sources.md#7_vectors/4_sources::lem::weights) this is $O(r_d^2+\log N)$. The leaf dimension and field degree are polynomial in $N$ by [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost) and [common_field](1_slots.md#7_vectors/1_slots::lem::common_field). The estimate uses the original leaf for both bounds. Only the compressed result of [coordinate](3_coordinates.md#7_vectors/3_coordinates::lem::coordinate) returns to the table. $\blacksquare$

---

## Returning to the genuine action

<a id="7_vectors/5_entries::prop::leaf"></a>`prop::leaf` << [def::oracle](#7_vectors/5_entries::def::oracle), [7_vectors/1_slots::def::chief_algebras](1_slots.md#7_vectors/1_slots::def::chief_algebras), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [7_vectors/3_coordinates::def::projections](3_coordinates.md#7_vectors/3_coordinates::def::projections)

**Proposition (One table at a homogeneous leaf).**
Fix a family of [projections](3_coordinates.md#7_vectors/3_coordinates::def::projections) at the leaf. Suppose that with the source of [oracle](#7_vectors/5_entries::def::oracle) each exact entry for that family has an algorithm using $2^{O(\mathsf F(d))}N^{O(1)}$ local work without external requests. Then the vector comparison at the leaf requires one compatible table on the actual group and at most $2^{O(\mathsf F(d))}N^{O(1)}$ further work. The table has $(m+2)^{O(1)}$ rows with $m$ the leaf dimension. Its total bit length is $(\mathfrak q_d N)^{O(1)}$.

**Proof.**

1. **Entries.** For $x^{\otimes4}$ and $y^{\otimes4}$ use all outputs of the chosen family. They are jointly injective, since a left inverse for each local injection gives a left inverse for their tensor product as in [labels](3_coordinates.md#7_vectors/3_coordinates::lem::labels). Each coordinate map is onto. Thus the kernel rule gives a unique genuine arrow for each group element and source label. For each pair of labels $\alpha,\gamma$ the supplied algorithm returns
   $$
     \{g\in H:\alpha^g=\gamma,\quad
            \pi_\alpha(x^{\otimes4})D_{\alpha,g}=\pi_\gamma(y^{\otimes4})\}.
   $$
   The number of label pairs is at most $(m+2)^{O(1)}$ by [projections](3_coordinates.md#7_vectors/3_coordinates::def::projections). Here $m\le u$ by [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost). Store only compressed generators and one representative for each nonempty entry.

2. **Compatibility.** The genuine coordinate maps compose and invert. In particular following a match, the inverse of another match at the same target, and then a match from this second source carries the first vector component to the last. This gives ternary closure. Matching every label with one group element gives equality of the fourth powers since the coordinate family is jointly injective. Conversely any fourth-power solution matches all the labels.

3. **Second scalar test.** Treat zero vectors directly. For nonzero $v,y$ with $v^{\otimes4}=y^{\otimes4}$ choose a linear functional $\lambda$ with $\lambda(v)\ne0$. Contract the last three tensor factors to obtain
   $$
                          \lambda(v)^3v=\lambda(y)^3y .
   $$
   Thus $\lambda(y)\ne0$ and $v,y$ are proportional, also in characteristic two. When coordinates were extended to a larger field, the proportionality scalar for two vectors over the original field belongs to that field, as seen from one nonzero coordinate.

   Every original solution survived, and every survivor carries the source line to the target line. Apply [line](../3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line) on the returned coset in the **original linear action**. The entry tests have already imposed equality of the actual coordinates in the fourth power. The proportionality scalar has fourth power one. In characteristic two the only possibility is one since $X^4-1=(X-1)^4$. In every characteristic the second test imposes scalar one in the action on $V$, excluding all other fourth roots of unity when present. It requires no further request. $\blacksquare$

---

<a id="7_vectors/5_entries::thm::ordinary"></a>`thm::ordinary` << [def::oracle](#7_vectors/5_entries::def::oracle), [7_vectors/4_sources::def::source](4_sources.md#7_vectors/4_sources::def::source), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [7_vectors/3_coordinates::def::projections](3_coordinates.md#7_vectors/3_coordinates::def::projections)

**Theorem (Ordinary transport).**
If one uniform deterministic algorithm constructs a family of [projections](3_coordinates.md#7_vectors/3_coordinates::def::projections) and computes its entries as in [leaf](#7_vectors/5_entries::prop::leaf) at every homogeneous leaf, then ordinary transport satisfies [oracle](#7_vectors/5_entries::def::oracle) with the same exponent $\mathsf F(d)$.

**Proof.**

1. Pass to the endomorphism field as in [chief_algebras](1_slots.md#7_vectors/1_slots::def::chief_algebras). Iterate [chief_split](1_slots.md#7_vectors/1_slots::lem::chief_split) to reach homogeneous leaves. On a split, solve each entry by transporting in a summand under its stabilizer with the target moved back. Complete one table on the current group. At a leaf apply [leaf](#7_vectors/5_entries::prop::leaf). Every restriction of the acting group, change of scalars and passage to a summand here preserves the original source by [inherit](4_sources.md#7_vectors/4_sources::lem::inherit). We do not assert that the fourth power itself has such a source.

2. At most $2u^3$ nodes occur by [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost). Each split uses one table with $z\le u$ rows. The $z^2$ comparisons used to construct it are already counted as child nodes. Each leaf also gives just one table, with $(u+2)^{O(1)}$ rows. All auxiliary group changes inside a coordinate entry end in a single answer on the original section. In particular neither an index of subgroups tried locally nor the length of a list of matrices multiplies the number of tables.

3. Store subgroup generators on the original cover and fresh matrices in the current basis. The product of the field degree and dimension before forming the fourth power is at most $u$. Use [common_field](1_slots.md#7_vectors/1_slots::lem::common_field) and construct the chosen family of [projections](3_coordinates.md#7_vectors/3_coordinates::def::projections) only inside a leaf. Compression gives the claimed record lengths. The table operations and field computations outside the coordinate comparisons have cost $(\mathfrak q_d N)^{O(1)}$. Summing the local times gives the assertion by [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). $\blacksquare$

---

<a id="7_vectors/5_entries::cor::requests"></a>`cor::requests` << [def::oracle](#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Corollary (Ordinary transport by short requests).**
Ordinary transport satisfying [oracle](#7_vectors/5_entries::def::oracle) takes $(d+u+2)^{O(1)}$ short requests over $G$ with the same length and local time bounds.

**Proof.**
A table of $m_0$ rows in a section of the original group takes $(d+m_0+2)^{O(1)}$ requests by [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables). Substitute once, using [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution). In [oracle](#7_vectors/5_entries::def::oracle) both $m_0$ and the number of tables are polynomial in $u+2$. All lifts use [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). The product of these two polynomial counts has the claimed bound. The additional record operations use $(\mathfrak q_d N)^{O(1)}$ time by [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). $\blacksquare$

---

## Specialization to enumeration

<a id="7_vectors/5_entries::cor::enumeration"></a>`cor::enumeration` << [def::oracle](#7_vectors/5_entries::def::oracle), [5_positions/4_ordinary::def::tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [6_auxiliary/19_light::def::widths](../6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [1_model/1_target::def::rate](../1_model/1_target.md#1_model/1_target::def::rate)

**Corollary (Ordinary transport by batch enumeration).**
There is a uniform deterministic implementation of [oracle](#7_vectors/5_entries::def::oracle) for $\mathsf F(d)=d\log(d+2)$ with local work $2^{O(\mathsf E(d))}N^{O(1)}$. The number of table requests and their row counts remain bounded by fixed polynomials in the original dimension plus two. Each request has length $(\mathfrak q_d N)^{O(1)}$.

**Proof.**

1. **Inside a batch.** Use [elementary_span](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span) on the faithful permutation action left after fixing the local array. Among at most $t!$ permutations on $t$ letters, retain one success and generate the subgroup from differences with this success. Keep its correcting unit. The empty case certifies failure. By [mixed](../6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed), reinstating the array representatives and merging answers produces one span coset. Complementary questions are asked only after this merge. In particular there is no call on the complement for every successful permutation.

2. **The batch parameter.** In a leaf of dimension $m$ put $u=\max(d,\lceil\sqrt{\lceil\log m\rceil}\rceil)$. The batch size is $O(u)$, so [enumeration_price](../2_groups/3_services.md#2_groups/3_services::lem::enumeration_price) applies with local parameter $u$. When $u>d$ we have $u\lceil\log(u+2)\rceil=O(u^2)=O(1+\log m)$. Therefore
   $$
       \mathsf E(u)=O(\mathsf E(d)+1+\log m),\qquad
       2^{O(\mathsf E(u))}\le 2^{O(\mathsf E(d))}(m+2)^{O(1)} .
   $$
   The group restriction, the other local branches and the scalar corrections are included in [entries](#7_vectors/5_entries::prop::entries). That argument uses the initial coordinates and the source on the original module.

3. **Leaving the leaf.** Each entry is computed with no external questions. Use [leaf](#7_vectors/5_entries::prop::leaf) once per homogeneous leaf, then [ordinary](#7_vectors/5_entries::thm::ordinary) to assemble the tables. Its split count is polynomial in the original dimension, regardless of $u$ or of the number of permutations tried. Finally [rate](../1_model/1_target.md#1_model/1_target::def::rate) gives $\mathsf F(d)\le\mathsf E(d)\le2\mathsf F(d)$. This proves the required local estimate at the original parameter. $\blacksquare$

---

## Specialization to the linear exponent

<a id="7_vectors/5_entries::cor::linear"></a>`cor::linear` << [def::oracle](#7_vectors/5_entries::def::oracle), [6_auxiliary/19_light::def::widths](../6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Corollary (Ordinary transport in single-exponential time).**
There is a deterministic implementation of [oracle](#7_vectors/5_entries::def::oracle) for $\mathsf F(d)=d$ with local work $2^{O(d)}N^{O(1)}$. The number of table requests and the number of rows in each are bounded by fixed polynomials in the original dimension plus two. Each request has length $(\mathfrak q_d N)^{O(1)}$.

**Proof.**
Take the local parameter $u=\max(d,\lceil\sqrt{\lceil\log m\rceil}\rceil)$ in a leaf of positive dimension $m$. For a batch $B$, the group $M^\circ$ of elements with identity local maps acts faithfully on $B$. Pull the target back by each right coset representative of $M^\circ$ in $M_B$. Apply [span](../6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) on the resulting $|B|$ letters with the original commuting algebra. This gives the linear choice $L(t)=t$ in [mixed](../6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed). Indeed $|B|=O(u)$ and
$$
 [M_B:M^\circ]\le 2^{\sum_{v\in B}\ell_v}
                 \le 2^{O(u+r_u^4)}=2^{O(u)} .
$$
The local arrays bound the index by counting left cosets. Inversion preserves their number. Restore the right representatives, merge all successful translates and recover a unit at the chosen representative before passing the combined answer to the complement. Empty results invoke no continuation. The number of continuations does not acquire the index factor.

The argument of [entries](#7_vectors/5_entries::prop::entries) uses the permutation source of the original module. It gives $\omega=O(r_d^2+\log N)$, and $u>d$ implies $u^2=O(1+\log m)$. Since $m$ is polynomial in $N$, the local work including the other cosets and the record manipulations is bounded by
$$
  m^{198}2^{O(\omega+u)}(\mathfrak q_d N)^{O(1)}
        =2^{O(d)}N^{O(1)}
$$
by [short_price](../2_groups/3_services.md#2_groups/3_services::lem::short_price). Each entry is finished before leaving the leaf. Use [leaf](#7_vectors/5_entries::prop::leaf) for one table and [ordinary](#7_vectors/5_entries::thm::ordinary) for the split tree. Those counts involve the original dimension and include no factor for the number of local span tests. $\blacksquare$
