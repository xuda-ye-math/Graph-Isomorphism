---
namespace: 5_positions/4_ordinary
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - 1_support.md
  - 2_lifts.md
  - 3_batches.md
---

# Local groups and equality at positions

We specify the two subspace problems, solve agreement on regular fibers and use batches to process large lists of local groups whose individual orders have bounded logarithms. These routines do not require an auxiliary subspace solver.

## Subspaces and cyclic generators

<a id="5_positions/4_ordinary::def::tasks"></a>`def::tasks` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [5_positions/3_batches::def::projective](3_batches.md#5_positions/3_batches::def::projective)

**Definition (Two subspace problems).**
Let $G$ be given on $s$ letters and let $H$ be a quotient of $G$. Matrix lifts of generators specify a projective action $\rho$ of $H$ on an $m$-dimensional space $V$ over a finite field $F$. Let $\mathbf U,\mathbf U'$ be ordered lists of equal length of subspaces of $V$. Require the entire coset of $h\in H$ satisfying
$$
                U_i\rho(h)c=U'_i\qquad\text{for every }i .
$$
In ordinary transport $c=1$. In auxiliary transport one may use any one common unit $c$ of a unital algebra $C\le\operatorname{End}_F(V)$ commuting with the lifts. The lists may have one member. All subspaces are given by bases. The explicit input length $N$ includes the characteristic by value and bounds $s,m$.

---

<a id="5_positions/4_ordinary::lem::elementary_span"></a>`lem::elementary_span` << [def::tasks](#5_positions/4_ordinary::def::tasks), [5_positions/3_batches::def::projective](3_batches.md#5_positions/3_batches::def::projective)

**Lemma (One subspace by enumeration).**
Take one subspace on each side, an actual permutation group $H\le S_t$ and the correcting algebra $C$ of [tasks](#5_positions/4_ordinary::def::tasks). There is a deterministic algorithm of bit cost
$$
                         2^{O(t\log(t+2))}N^{O(1)}
$$
that returns the empty answer or the full coset and a correcting unit for its representative. It issues no external requests.

**Proof.**

1. Reject unequal dimensions. For two zero spaces return $H$ with the identity unit. Otherwise use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to test membership in $H$ for each permutation of the $t$ letters. Evaluate a lift of each member on the given matrices by the straight-line program from the test. Its scalar ambiguity has no effect on a subspace.

2. For a fixed label $g$, apply [unit_test](2_lifts.md#5_positions/2_lifts::lem::unit_test) with the extra tensor factor one-dimensional to $U\rho(g)$ and $U'$. This gives a correcting unit on success and rejects precisely the other permutations. All tests, including those for unsuccessful labels, take polynomial time per permutation.

3. The lifts commute with $C$ and their scalar defects fix subspaces. Thus the label action descends to the set of $C^\times$-orbits of subspaces. If $h_0$ succeeds, the successful labels form the right coset of the stabilizer of the source orbit through $h_0$. Generate that subgroup from the differences $hh_0^{-1}$ and compress on the original letters. Keep one unit for $h_0$. If the list is empty, reject. The number of permutations is $t!\le(t+2)^t$, including $t=0$. $\blacksquare$

---

<a id="5_positions/4_ordinary::lem::equalizer"></a>`lem::equalizer` << [5_positions/3_batches::def::mixed](3_batches.md#5_positions/3_batches::def::mixed), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Intersection by agreement at positions).**

Suppose a group $S$ acts faithfully by position permutations and local maps on $D$ positions, with the local groups given on their regular domains. Intersecting two cosets in $S$ takes at most $2^{6D}$ recursive visits and $2^{O(D)}$ times polynomial work in the explicit domains and generator lists. The same bound applies to two independent factors supported on disjoint position sets of total size at most $D$.

**Proof.**

1. **Agreement.** In the product of the two input cosets seek pairs $g=(g_1,g_2)$ with $\delta(g)=g_1g_2^{-1}=1$. On a subset $I$ require $\delta(g)\in L_I$, the subgroup fixing its positions with all local maps trivial. Equivalently, $g_1,g_2$ give the same image of the identity point in every regular fiber indexed by $I$.

   The recursive input is a coset of $K\le S\times S$ whose first projection preserves $I$ setwise. Its successful pairs are ternary closed. For three of them $g,h,k$, put $a=g_1h_1^{-1}$. Then

   $$
               \delta(gh^{-1}k)=a\bigl(\delta(k)\delta(h)^{-1}\bigr)a^{-1}\delta(g)
                  \in L_I
   $$

   since $a$ normalizes $L_I$. To check the order of the factors, write the three pairs in the same right coset $Kz$. Then $gh^{-1}\in K$ and $a$ belongs to the first projection of $K$. Substitution in the right-hand side cancels $h_1,h_2,g_1$ at the adjacent inverse pairs, leaving $g_1h_1^{-1}k_1 k_2^{-1}h_2g_2^{-1}$. No preservation of $I$ by the second projection is needed.

2. **Halving.** Choose $J\subseteq I$ of size $\lfloor|I|/2\rfloor$. Split the coset using the orbit of $J$ under the first projection of $K$. This gives at most $2^{|I|}$ right cosets of the subgroup preserving both halves. In each, solve on $J$ first. If it succeeds, solve on $I\setminus J$ within the answer. Its subgroup still preserves the second half in the first projection. Merge all successes by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets).

   An empty subset needs no test. For a singleton use the orbit of the pair of identity points under $K$. For each orbit point apply the two coordinates of $z$ and check equality of the resulting points. The transporter to the orbit point is a coset of the pair stabilizer. Append $z$ and merge the successful cosets by step 1. The orbit size is at most the square of the total regular degree. Equality at the identity point determines the local map because the local action is regular.

3. **Cost.** Compress generator lists on both entry and return by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). At size $v\ge2$, with $j=\lfloor v/2\rfloor$, the number of visits is at most

   $$
                  1+2^v(2^{6j}+2^{6(v-j)})\le 2^{6v}.
   $$

   The orbit, Schreier and merge operations at each visit take $2^{O(D)}$ times polynomial work. Agreement on all positions forces equality by faithfulness. Project to the first coordinate. For disjoint factors use the faithful action on the union of the two domains. $\blacksquare$

---

<a id="5_positions/4_ordinary::thm::local"></a>`thm::local` << [5_positions/3_batches::def::mixed](3_batches.md#5_positions/3_batches::def::mixed), [5_positions/3_batches::def::batch](3_batches.md#5_positions/3_batches::def::batch), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters), [def::tasks](#5_positions/4_ordinary::def::tasks)

**Theorem (Local positions).**
For mixed transport with only local positions, let $R$ be the position image of $H$ and choose an integer $\ell\ge\max(\{\eta(R)\}\cup\{\ell_v:v\text{ a position}\})$. The input measure $N\ge16$ includes generators of the groups, the explicit regular domains, matrices, vectors, a basis of the coefficient algebra, the field data and the characteristic by value. With the field and input conventions of [tasks](#5_positions/4_ordinary::def::tasks), the exact coset is computable in
$$
                    2^{O(D+\ell^3)}N^{O(1)}
$$
bit operations, without intersection requests to an outside group.

**Proof.**

1. **Choice of batches.** Use the original $D$ to set $t=\ell+\lceil\log(D+1)\rceil$ and $b=t^2$ throughout. With zero positions compare the cyclic subspaces. With at most $b$ positions left take all as one batch. Otherwise choose $b$ positions as follows. Take whole orbits whenever possible in a fixed order. In the partially used orbit take whole children of its tree from [forest](1_support.md#5_positions/1_support::def::forest), descending into just one child at each level until the required size is reached.

   Fixing the children setwise at each node on this partial path preserves the chosen set. The index of doing so is bounded by the product of the primitive orders on that path. The position images stay sections of $R$ by [products](3_batches.md#5_positions/3_batches::lem::products). Since the child counts multiply to at most $D$, [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive) bounds the orbit length of the chosen set by $2^{14\ell\log(D+1)}$.

   Denote the chosen $b$-set by $B_0$ and the current position image by $R'$. Form all unions of a translate of $B_0$ and a nonempty subset of at most $t$ current positions. The resulting family is invariant and covers every required set by containment. In particular the extra subset may lie inside the chosen translate. The number of batches is at most

   $$
      |B_0^{R'}|\sum_{j=1}^{t}\binom Dj
           \le (D+1)^{14\ell+t}=2^{O(t^2)} .
   $$

   One can encode a subset by listing its increasing elements and padding a length-$t$ list by zeros. This explains the second factor. Even the square of the displayed bound is $2^{O(t^2)}$. Find the batches and transporters by generator search. Each batch has size at most $b+t$.

2. **Calls.** In a batch of size $v\le t^2+t$ each [test](2_lifts.md#5_positions/2_lifts::def::tests) fixes at most $t+1$ regular identity points and watches $O((1+\log v)^3)$ additional positions. Only the former cost local choices. The log of the number of tests and the log of each index are both

   $$
            O\bigl((t+1)(t+\log(v+1))+(1+\log(v+1))^4\bigr)=O(t^2).
   $$

   By [entry_coset](3_batches.md#5_positions/3_batches::lem::entry_coset) only one child is needed per test coset and batch pair. No letter signs occur. Thus a node has at most $2^{O(t^2)}=2^{O(b)}$ children. Each nonfinal batch removes at least $b$ positions, and at the last step a single batch removes all remaining positions. The depth is at most $\lceil D/b\rceil$, so the tree has $2^{O(b\lceil D/b\rceil)}\le2^{O(D+b)}$ nodes for $D>0$. The base with no positions compares cyclic subspaces directly. At every return use the smaller answers to compute the entries and apply [exact](3_batches.md#5_positions/3_batches::prop::exact). This proves correctness by induction on the number of positions.

3. **Other work.** The batch group has at most

   $$
                2^{(b+t)(\ell+\log(b+t))}=2^{O(t^3)}
   $$

   elements. Its enumeration for alignment, construction of lifts and recombination multiplies only local work. The ambient group and all independent products in a split have faithful degree at most $D2^\ell$. By [equalizer](#5_positions/4_ordinary::lem::equalizer) their intersections take $2^{O(D+\ell)}$ times polynomial work. This also supplies all table requests in [exact](3_batches.md#5_positions/3_batches::prop::exact).

   The dimensions never increase. Store a basis of each algebra, fresh matrices for the full complement generators and compressed cosets on the current domain. The field is unchanged. These records have size polynomial in $N+D2^\ell$ independently of depth. The tests, tables and solvable transports therefore fit $2^{O(D+t^3)}N^{O(1)}$ per node.

   Multiplying that work by the node bound adds $O(D+b)$ to its exponent. Since $b=t^2$ and $t^3=O(\ell^3+\log^3(D+1))=O(\ell^3+D)$, the claimed bound follows. In particular the enumeration of all batch maps is performed once per node for local computations. Its size does not enter the branching factor. $\blacksquare$
