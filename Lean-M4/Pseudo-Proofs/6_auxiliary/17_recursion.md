---
namespace: 6_auxiliary/17_recursion
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/4_mass.md
  - 1_forest.md
  - 2_tables.md
---

# Counting the complete auxiliary recursion

A non-full comparison can both request smaller comparisons and force a later restriction of the original problem. These operations produce different children of the same computation. We count the cost of the two choices separately and keep the normalization forest whenever the letters do not change.

## The exact procedure

<a id="6_auxiliary/17_recursion::def::contract"></a>`def::contract` << [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair), [6_auxiliary/1_forest::def::normal](1_forest.md#6_auxiliary/1_forest::def::normal)

**Definition (Restriction contract).**

On a nontrivial group normalized with $\delta=1/12$ a restriction procedure for [pair](2_tables.md#6_auxiliary/2_tables::def::pair) certifies success of every label, certifies emptiness, or returns a proper coset containing all solutions. In the last case there is no promise that any label succeeds. Outside recursive requests it costs $2^{O(s)}N^{O(1)}$ bit operations with fixed exponents. For some absolute $c\ge1$, one invocation makes at most one of the following families of requests.

- **A smaller restriction.** One restriction on the same normalized group with strictly smaller charged dimension. Returning that answer, with any necessary translation, ends the current restriction. Only the enclosing exact solver may continue the original problem.
- **Same letters.** Up to $b^c$ exact requests on subgroups of the current group on the same letters, each of charged dimension at most $m/b^{1/16}$ for a common integer $b\ge2$.
- **Fewer letters.** Up to $2^{cs}$ exact or restriction requests on groups on at most $3s/4$ letters in charged dimension at most $2^{cs}m$.

Here $m$ is the caller’s dimension over its field. If $M,M^{\prime}$ are the corresponding dimensions over the initial field, the same-letter test is the integral inequality $b(M^{\prime})^{16}\le M^{16}$. A degree reduction requires $4s^{\prime}\le3s$. The request bounds count actual occurrences, including unsuccessful tests. A new dimension is charged after multiplying by the degree of the new field over that field. Use explicit field data. Zero-dimensional comparisons are handled in the local work. Ordinary requests use fresh vectors, bases and compressed permutation generators with their lift matrices. Answers are compressed cosets.

A same-letter request on a right translate must have an empty or coset answer. On each normalized translate with the series of [series](1_forest.md#6_auxiliary/1_forest::def::series), allow a local answer or a local conversion to an ordinary instance within the dimension bound. If $m/b^{1/16}<1$, no positive dimension fits. Charge normalization and all conversions to the caller. Its local work bounds the number submitted, each with at most $2^{O(s)}$ normalized translates.

---

<a id="6_auxiliary/17_recursion::lem::exact"></a>`lem::exact` << [def::contract](#6_auxiliary/17_recursion::def::contract)

**Lemma (Using restrictions to obtain the entire coset).**
Under the restriction contract one can solve the exact vector problem on any permutation subgroup, including translated requests. Along any path at fixed degree $s$ the sum of log indices of all enumerated normalization splits is $O(s)$.

**Proof.**

1. **Normalize.** Use [forest](1_forest.md#6_auxiliary/1_forest::thm::forest) with $\delta=1/12$. Enumerate all right translates of the normalized subgroup. On a translate $K r$ of an ordinary instance, use $K$ with target $y\rho(r)^{-1}$ by [pair](2_tables.md#6_auxiliary/2_tables::def::pair). Restore $r$ on the right when returning. For an entry requiring conversion use the promised conversion on each normalized translate once. Evaluate all lifts by [words](2_tables.md#6_auxiliary/2_tables::lem::words). At a trivial group use [specified](2_tables.md#6_auxiliary/2_tables::lem::specified).

2. **Restrict.** On the resulting normalized instance, answer the probes needed for the restriction. A requested restriction on fewer letters can be answered exactly. Full success or rejection ends this branch. For a proper containing coset $Lz$, continue the **original** vector problem on $L$ with target $y\rho(z)^{-1}$. Keep the original field, dimension, lifts and algebras. This is one continuation, irrespective of the index of $L$. A sequence of smaller terminating restrictions has only this one continuation at its outermost level.

   For each same-degree probe or continuation copy the current forest. A subgroup supplied by the reduction is a cut. Enumerate only the subsequent normalization translates, retaining the decomposition unchanged on the same normalized group. A fresh forest starts only when the degree decreases. This is exactly the repeated use covered by [forest](1_forest.md#6_auxiliary/1_forest::thm::forest), proving the claimed index bound.

3. **Terminate and merge.** Along a dependency path compare lexicographically the degree, group order and positive dimension charged over the initial field. A proper normalization or continuation decreases the group order. At fixed degree and group any probe decreases the charged dimension. A conversion on a normalized translate introduces no new split, and a zero-dimensional problem is terminal. Thus the recursion terminates.

   Inductively, every proper restriction retains all successes and the continuation decides which of its labels actually succeed. The surviving translates have union empty or a coset by [pair](2_tables.md#6_auxiliary/2_tables::def::pair) or the translated-entry promise. Merge by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) and compress by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). $\blacksquare$

---

## The tree bound

<a id="6_auxiliary/17_recursion::lem::count"></a>`lem::count` << [def::contract](#6_auxiliary/17_recursion::def::contract)

**Lemma (A uniform number of visits).**
Starting with $s_0,m_0\ge1$, the number of visits in [exact](#6_auxiliary/17_recursion::lem::exact), including the restrictions inside each exact request, is $2^{O(s_0)}m_0^{O(1)}$.

**Proof.**

1. **The size of a visit.** Measure the current positive dimension $m$ over its field $F$ by $M=m[F:F_0]$ over the initial field $F_0$. At fixed degree $s$, let $\mu\le256s$ be any nonnegative integral mass falling strictly at every proper subgroup, for instance $\tau_0$ by [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size). Keep the forest across all cuts on the same letters.

   Let $f$ be the maximum remaining sum of $\lceil\log k\rceil$ over paid normalization indices $k>1$, allowing arbitrary supplied cuts. Include the empty path. By [forest](1_forest.md#6_auxiliary/1_forest::thm::forest) and $\lceil\log k\rceil\le2\log k$ this is an integer between zero and $Cs$ for some absolute integer $C$. It is only a proof quantity. A supplied cut cannot increase $f$. A paid split into $k$ translates has $k2^{f'}\le2^f$ on every child, by prefixing its possible continuations with that split. The same inequality holds if several paid steps are combined.

2. **Inductive allowance.** Take the integer $c$ from [contract](#6_auxiliary/17_recursion::def::contract), rounding it up if necessary. Define
   $$
       p_0=16(c+2)+1,\qquad A=4(514+C+c+cp_0),\qquad
       W=4\cdot2^{As+2\mu+f}M^{p_0}.
   $$
   At a paid split, each child has $4kW'\le W$ by the forest inequality and the unit drop in $\mu$. Omit index-one splits. For the single continuation in a proper containing coset the same argument with $k=1$ gives $4W'\le W$. This continuation uses the original dimension and the original algebras.

   A family of $k$ probes on the same letters has $k\le b^c$ and $b(M')^{16}\le M^{16}$, with $b\ge2$. The mass and forest allowance do not increase. As $4k\le b^{c+2}$, we have $4k(M')^{p_0}\le M^{p_0}$ and again $4kW'\le W$.

   For $k$ probes of smaller degree, use $4s'\le3s$, $k\le2^{cs}$ and $M'\le2^{cs}M$. Allow a fresh mass and forest at the child. Since $s\ge1$,
   $$
       2+cs+cp_0s+2\mu'+f'
       \le(514+C+c+cp_0)s\le A(s-s').
   $$
   Thus $4kW'\le W$ here as well. In either family sum over the actual occurrences in the [ordered computation](../1_model/2_machine.md#1_model/2_machine::def::dialogue), including repeated or rejected requests. For $k=0$ the sum is zero.

3. **Returning to the original problem.** A terminating chain of smaller restrictions has length at most $M$ by strict integral decrease. Its final family of probes spends at most a quarter of the enclosing allowance, since $W$ does not increase along the chain. Any continuation is a sibling of those probes and costs at most another quarter. The exact node and its chain contribute at most $M+1\le W/2$. A normalization node pays one visit and at most $W/4$ for all its translates. These inequalities prove the visit bound by induction. At the root it is at most
   $$
                  2^{2+(A+512+C)s_0}m_0^{p_0}.
   $$

4. **Dimension for the local charges.** The degrees $s_j$ at fresh starts satisfy $\sum_j s_j\le4s_0$. Along a path only decreases in degree can inflate the charged dimension. Thus $M\le M_*:=m_0\,2^{4cs_0}$. Returning from a smaller probe to its parent restores the parent's data before any continuation. $\blacksquare$

---

<a id="6_auxiliary/17_recursion::thm::recursion"></a>`thm::recursion` << [def::contract](#6_auxiliary/17_recursion::def::contract)

**Theorem (Uniform auxiliary recursion).**

A uniform deterministic procedure satisfying the restriction contract yields an exact algorithm of bit cost
$$
                             2^{O(s)}N^{O(1)}
$$
on arbitrary permutation subgroups on $s$ letters.

**Proof.**

Apply [exact](#6_auxiliary/17_recursion::lem::exact) and [count](#6_auxiliary/17_recursion::lem::count). At each recursive boundary take fresh field coordinates by [refresh](2_tables.md#6_auxiliary/2_tables::lem::refresh). The absolute field degree is at most $M_*$ times the initial one since the charged dimension bounds the product of extension degrees at every positive-dimensional visit. The characteristic is unchanged.

Transmit only vectors, bases for the two algebras, and matrices on compressed permutation generators. An algebra on an $m$-dimensional space needs at most $m^2$ basis matrices. Thus every new instance and compressed reply has length bounded by a **fixed** polynomial in $s_0,M_*$ and the initial field data. A child needs no record of how its basis arose inside a larger tensor space.

Local temporary spaces and the conversion of translated entries use the local bound and need not cross the recursive boundary. Thus the cost per visit, including polynomial dependence on returned lists and the construction of the normalization, is bounded by $2^{O(s_0)}$ times a fixed polynomial in the original input. Multiplying by the visit bound preserves that form. Dimension zero and the empty or singleton permutation domain require only direct tests. $\blacksquare$
