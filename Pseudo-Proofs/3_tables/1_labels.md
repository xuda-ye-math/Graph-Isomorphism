---
namespace: 3_tables/1_labels
imports:
  - ../1_groups/1_presentations.md
---

# Restricted coset labels and sparse matching

Rows may encode cosets by sets of injections. Grouping the rows and then splitting one subgroup into cosets gives two different size changes. We bound the total number of nodes and the maximum row count separately.

## Grouping and fragmentation

<a id="3_tables/1_labels::def::labels"></a>`def::labels` << [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table)

**Definition (Label state).**
Let $\pi:H\to P\le\operatorname{Sym}(E)$ be onto. Partition $E$ into $r$ clusters of the same size, transported by $P$. Identify them with a common set of size at most $2^u$. All local bijections of $P$ in those identifications belong to a listed group of order at most $2^u$. Take $u\ge 1$.

Choose disjoint subsets $A,C\subseteq E$ and write $D=A\cup C$. A subgroup $\bar M\le P$ preserves each of $A,C$. A label is a set of injections
$$
            L_D(\gamma)=\{(m\gamma)|_D:m\in\bar M\},\qquad \gamma\in P.
$$
Store the sets $A,C$, generators of $\bar M$ and one $\gamma$ per label. All operations below use this description without enumerating the injections in a label. On each side the labels are distinct and have the same restriction to $C$ as sets of injections. The common restriction may differ between sides. A compatible table in $H$ is given between the two lists, with each entry carrying its source label to its target by postcomposition with $\pi(h)$. An answer must biject the lists.

The restrictions used here are related to the labeling cosets of [SW](../references.md#references::ref::SW). For different source and target lists the table condition is bipartite. The three factors in its closure rule go from a source to a target, back to a source and on to a target. A single group element must induce the entire bijection by postcomposition. When $D=A=E$ and $C$ is empty the labels are ordinary right cosets.

There are two different sets in a label. The domain $D$ is fixed, while an individual injection has image $D^\gamma$. Two labels with the same image can still differ as sets of injections. For example, on three points with $\bar M=A_3$ and $D=E$, an even and an odd representative give different labels although both images equal $E$. Every equality test below compares the sets of maps.

---

<a id="3_tables/1_labels::lem::labels"></a>`lem::labels` << [def::labels](#3_tables/1_labels::def::labels), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (Transport and restriction).**
The label transporter in $P$ from $L_D(\gamma)$ to $L_D(\delta)$ is
$$
                        \gamma^{-1}\bar M P_{(D)}\delta,
$$
where $P_{(D)}$ fixes every point of $D$. Its preimage in $H$ can be imposed by one intersection per entry. Agreement on $D$ implies agreement after restriction to every subset of $D$.

**Proof.**

If $g$ carries the source label to the target, then $(\gamma g)|_D=(m\delta)|_D$ for some $m\in\bar M$. Equivalently $\gamma g\delta^{-1}m^{-1}$ fixes $D$ pointwise. Conversely suppose $\gamma g\delta^{-1}=pm$ with $p\in P_{(D)}$. For $n\in\bar M$ every point of $D$ stays in $D$ under $n$, so

$$
                 (n\gamma g)|_D=(npm\delta)|_D=(nm\delta)|_D .
$$

As $n$ varies, $nm$ runs through $\bar M$. This proves equality of the labels as sets of maps. The order of the two middle subgroups may be interchanged since $\bar M$ normalizes $P_{(D)}$. Compute the pointwise stabilizer by [sift](../1_groups/1_presentations.md#1_groups/1_presentations::lem::sift) and pull back by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets). Finally, restriction commutes with postcomposition on every individual map, proving the last claim. $\blacksquare$

---

<a id="3_tables/1_labels::lem::split"></a>`lem::split` << [def::labels](#3_tables/1_labels::def::labels), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (The two recursive operations).**
Reject unequal list sizes. Empty lists impose no restriction, and a single pair uses its entry. Write $M=\bar M^D$ for the action on $D$. For at least two labels per side and $|A|\ge 2$ the following rules give all matches.

1. If $M$ is intransitive on $A$, write $A=A_1\sqcup A_2$ with two nonempty invariant sets. Group labels by restriction to $C\cup A_1$. Solve pairs of equal-size groups on $A_2$ first and then solve the resulting table of groups on $A_1$.
2. If $M$ is transitive on $A$, choose a proper subgroup $M'$ of index $I$ and put $J=[M^C:(M')^C]$. Split every label into its $I$ fragments for $M'$. Choose one common source restriction of the fragments to $C$ and try its $J$ target restrictions. In each branch retain only the fragments with those restrictions. Solve recursively and take the union.

**Proof.**

1. **Grouping.** A full match carries a restriction class bijectively to another such class by [labels](#3_tables/1_labels::lem::labels) and the inverse map. Reject unequal size distributions. For each equal-size pair the active set is now $A_2$, the common set is $C\cup A_1$, and $\bar M$ is unchanged. The original entries already enforce the labels. Complete answers for pairs of classes form compatible cosets by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets). The new labels are the distinct restrictions to $C\cup A_1$ with active set $A_1$ and common set $C$. Matching this new table requires a single element to work on every class, which is exactly the original condition.

2. **Fragments.** Use the preimage $\bar M'$ of $M'$ in $\bar M$. A transversal for $M'\backslash M$ yields fragments with representatives $\tau\gamma$, using lifts $\tau$. These fragments are disjoint on $D$. On restriction to $C$ they give all cosets for $(M')^C$ within the given restriction, each with $I/J$ preimages. Thus every original label survives in every branch with $I/J$ fragments. Every side has the same list of possible restrictions for all of its labels.

   Here is the fiber count. Restriction is a surjection $M\to M^C$ carrying $M'$ onto $(M')^C$. Each right coset of $(M')^C$ has preimage a right coset of $M'\ker(M\to M^C)$. It therefore contains exactly $[M'\ker(M\to M^C):M']=I/J$ cosets of $M'$. Multiplication by the parent representative gives the same count for any label. The branch fixes the entire set of restricted injections on $C$. Each injection in that set remains available.

   Intersect the parent entry with the transporter of the two fragments from [labels](#3_tables/1_labels::lem::labels). Ternary closure holds since both constraints compose. A full solution maps the fragments bijectively and takes the chosen common restriction to one of the $J$ possible target restrictions. Thus it is considered in a branch.

   Conversely take an element matching the retained fragments in a branch. Each parent has at least one surviving fragment. Its match enforces the parent entry, which carries the entire parent label onto its prescribed target. Distinct parent labels have distinct translates under postcomposition. Since both parent lists have equal size, this yields the required bijection. Use [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets) to combine the branches. $\blacksquare$

---

## Listed local bijections

<a id="3_tables/1_labels::lem::terminal"></a>`lem::terminal` << [def::labels](#3_tables/1_labels::def::labels), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (One active point).**
If $|A|\le 1$, a label state can be solved with $2^{O(r+u)}$ times polynomial work and $\operatorname{CI}(H)$ calls.

**Proof.**

1. **Empty restriction.** For $A=\varnothing$ the common restriction on each side leaves at most one label. Otherwise $\bar M$ fixes the unique active point. Its image identifies each label on a given side because the remaining restriction is common. Regard these images as distinct marked points in $E$. Add dummy rows on every unmarked point. Allow a dummy row to go only to a dummy row, with the full point transporter there. This gives a compatible point table because every chain of three nonempty entries stays within its marked or unmarked kind. No new condition affects a bijection on the marked points.

2. **Cluster pairs.** For each pair of clusters enumerate the allowed local maps between them. For one map intersect the entries for all its point pairs. Every nonempty intersection enforces the map, and every actual map is listed. Combine the successful cosets, since the complete cluster entry has ternary closure.

3. **Complete matches.** Compute complete matches between equally sized subsets of clusters by increasing subset size. The empty pair admits $H$. For a nonempty pair choose one source cluster, try each target, intersect its entry with the answer on the remaining subsets, and combine. All these unions are cosets when nonempty by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets). There are at most $4^r$ subset pairs, and at most $2^u$ maps to try per cluster pair. $\blacksquare$

---

<a id="3_tables/1_labels::thm::sparse"></a>`thm::sparse` << [def::labels](#3_tables/1_labels::def::labels), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Theorem (Sparse label algorithm).**
For a label state with $t\ge 1$ labels per side and $|A|\ge 1$, assign an orbit $O$ of $M$ in $A$ meeting $s$ clusters weight
$$
          w(O)=3(s-1)+u\,\mathbf 1_{\{|O|>1\}},\qquad
          w=\max_O w(O).
$$
The recursive tree can be limited to $2^{4w}(2|A|-1)t^3$ nodes. At all descendants the row count before dummy rows is at most $2^wt$. Work and calls to $\operatorname{CI}(H)$ are at most $2^{O(r+u)}$ times polynomial in the initial input size.

**Proof.**

1. **Child weights.** In an intransitive step the child weights are no larger. In a transitive step meeting $s>1$ clusters, choose $M'$ stabilizing a specified set of $\lfloor s/2\rfloor$ of these clusters in the action on their intersections with $A$. The subgroup is proper by transitivity. Its index is at most $2^s$ by the subset orbit, and each resulting orbit meets at most $\lceil s/2\rceil$ clusters. Since $3\lfloor s/2\rfloor\ge s$, the weight decreases by at least $\log I$. If $s=1$ take the pointwise stabilizer of $A$ in $M$. Its index is at most $2^u$ by the listed local group and the new weight is zero.

2. **Grouping and matching.** Apply [split](#3_tables/1_labels::lem::split). In the grouping case with $p_j,q_j$ classes of size $j$ on the two sides the first calls have sum of cubed row counts

   $$
                \sum_j p_jq_j j^3\le t\Bigl(\sum_jp_jj\Bigr)\Bigl(\sum_jq_jj\Bigr)=t^3.
   $$

   The last call has at most $t$ rows. Since $(2|A_1|-1)+(2|A_2|-1)=2|A|-2$, the sum of the child budgets leaves at least $2^{4w}t^3$ for the parent. In the fragment case the children have the same active set as the parent. Each has weight at most $w-\log I$ and has $tI/J$ rows. Their total budget is at most

   $$
       J\,2^{4(w-\log I)}(2|A|-1)(tI/J)^3
               =\frac{2^{4w}(2|A|-1)t^3}{IJ^2}.
   $$

   Since $I\ge2$, the saving covers the parent. This is an induction on the decreasing active size in a grouping step and the decreasing weight at fixed size in a fragment step. The one-point cases use [terminal](#3_tables/1_labels::lem::terminal). Along any path the sum of the log indices is at most the initial $w$, so the row count can grow by at most $2^w$.

3. **Work per node.** Transversals are found by subset orbits or by a stabilizer chain on points. A lift of $M'$ can be computed by applying the stabilizer operations to $\bar M$ on the same domain. Equality and transport use [labels](#3_tables/1_labels::lem::labels). The explicitly stored lists at a node have lengths bounded by the row estimate, $|E|$, or $2^{\max(r,u)}$ in an orbit enumeration. Operations otherwise use the original degree and compressed generators. Since $w\le3(r-1)+u$, the work bound follows. $\blacksquare$

---

## Natural clusters

<a id="3_tables/1_labels::def::natural"></a>`def::natural` << [def::labels](#3_tables/1_labels::def::labels)

**Definition (Natural clusters).**
Keep the label states and notation of [labels](#3_tables/1_labels::def::labels), except that each of the $r$ clusters has at most $q$ points and no list of local bijections is assumed. The group $P$ and the subgroup $\bar M$ are given by generators. Only clusters of equal size may be matched. All transversals refer to the induced actions of these groups.

---

<a id="3_tables/1_labels::lem::natural"></a>`lem::natural` << [def::natural](#3_tables/1_labels::def::natural), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (Splitting the points of a cluster).**
For $t\ge1$ labels per side and $|A|\ge1$, give an orbit meeting $s$ clusters in $v$ points each weight
$$
              3(s-1)+3v,
$$
and let $w$ be the maximum weight. The number of recursive nodes is at most $2^{4w}(2|A|-1)t^3$. The number of rows before dummy rows at any descendant is at most $2^wt$. Split transversals have at most $2^{\max(r,q)}$ members. The point matching at a terminal uses at most $4^q$ subset pairs per cluster pair and $4^r$ subset pairs on clusters. The algorithm uses at most $2^{O(r+q)}$ times polynomially many elementary operations and intersections in the label group $H$.

**Proof.**

1. **Subset stabilizers.** The intersection sizes of an orbit with the clusters it meets are equal by transitivity. In a transitive step with $s>1$ stabilize a chosen half of the active clusters as in [sparse](#3_tables/1_labels::thm::sparse). The log index is at most $s$, and each new orbit meets at most $\lceil s/2\rceil$ clusters, with at most $v$ points in each.

   For $s=1$ and $v>1$ stabilize a chosen set of $\lfloor v/2\rfloor$ active points instead. Its log index is at most $v$ and the new orbits have size at most $\lceil v/2\rceil$. Both stabilizers are proper. In either case $3\lfloor z/2\rfloor\ge z$ for the integer $z\ge2$ being split. The weight drop pays for the log index.

   Compute both transversals by subset orbits. Apply [split](#3_tables/1_labels::lem::split) with these subgroups. Intransitive grouping never increases the individual weights. For index $I$ the sum of the cubed row counts in the fragment calls is at most $I^3t^3$, against the weight decrease giving a factor $I^4$. The induction and the product of indices in [sparse](#3_tables/1_labels::thm::sparse) give the two stated bounds.

2. **Terminal matches.** At a terminal use the dummy point rows of [terminal](#3_tables/1_labels::lem::terminal). Within a pair of equally large clusters build answers on equally sized subsets by increasing size. Start with the full group on the empty pair. Choose one source point, try each target, and intersect its entry with the solution on the rest. The union is the exact subset transporter respecting the entries. It is a coset when nonempty by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets).

   Each such match is a single common element of $H$, so the computed entry enforces any restrictions on the allowable local permutations. Repeat the subset procedure on the clusters. This gives the state counts, and $w\le3(r-1)+3q$ proves the operation bound. $\blacksquare$

---

<a id="3_tables/1_labels::cor::orbit"></a>`cor::orbit` << [def::natural](#3_tables/1_labels::def::natural), [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table)

**Corollary (An action induced from a small point set).**
Let a compatible table for $H$ have row action factoring through an image $P$ of $H$ given faithfully on $D\ge1$ points. Suppose also that the induced action on the row set is specified. For each orbit of $t$ rows, one may use [natural](#3_tables/1_labels::lem::natural) with $r=1$, $q=D$ and $w\le3D$, then intersect the answers in $H$. The resulting work and request count are $2^{O(D)}$ times a polynomial in the input length.

**Proof.**

Use a row stabilizer $\bar M\le P$ and an orbit transversal. Identify a row with the right coset carrying the chosen row to it. The entries transport these labels by construction. This is a label state with empty common set, so [natural](#3_tables/1_labels::lem::natural) applies. Orbits are invariant and a single group element must work on all of them. $\blacksquare$

---

## Subsets and triples of subsets

<a id="3_tables/1_labels::lem::subsets"></a>`lem::subsets` << [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (Tables on subsets).**

Let $H$ act on $D$ points. A table indexed by all subsets, or by triples of subsets, can be solved with $2^{O(D+1)}$ coset intersections in $H$ and $2^{O(D+1)}$ times polynomial local work. The same holds on an invariant subfamily. It suffices that the entries are empty or cosets and obey the rectangular inclusion of [table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table). In every test on a row $i$ the target used for $g$ is $i^g$.

**Proof.**

1. **Product rule.** On two coordinates, for every pair $i,j$ of first coordinates solve the second-coordinate problem with entries $T_{(i,u),(j,v)}$. Thus

   $$
              M_{ij}=\{g\in H:g\in T_{(i,u),(j,u^g)}\text{ for all }u\}.
   $$

   This definition does not yet enforce $i^g=j$. For $g\in M_{ij}$, $h\in M_{i'j}$, $k\in M_{i'j'}$ follow the second coordinate from $u$ to $u^g$, back to $u^{gh^{-1}}$, then to $u^{gh^{-1}k}$. The rectangle rule at these pairs places $gh^{-1}k$ in $M_{ij'}$. In particular, setting $i'=i$ and $j'=j$ gives $M_{ij}M_{ij}^{-1}M_{ij}\subseteq M_{ij}$. Thus every nonempty $M_{ij}$ is a coset by the final argument of [solution_coset](../1_groups/1_presentations.md#1_groups/1_presentations::lem::solution_coset).

   In the outer problem we test $g$ at $M_{i,i^g}$ for every $i$. Substituting $j=i^g$ in the display imposes precisely all original conditions. If a larger row set maps equivariantly onto the required row set, use the entries of the two images. Equivariance ensures the right targets and surjectivity ensures that no test is lost.

2. **Halving the subset size.** Start with the least power of two at least $\max(1,D)$. To solve on subsets of size at most $2b$, pull back by union of two subsets of size at most $b$ and use the product rule. If $m_b=\sum_{j=0}^b\binom Dj$, this creates $m_b^2+1$ calls on the smaller domain. For $b\le D$, pad a subset to size $b$ in a fixed order with new points from a set of size $b$. Hence

   $$
                 m_b\le\binom{D+b}{b}\le(e(1+D/b))^b .
   $$

   Let the initial power be $L$. If $D\ge1$, then $D\le L<2D$. At level $j\ge1$ use $b=L/2^j$ until $b=1$. The logarithm of the branching factor $m_b^2+1$ is $O(b\log(2+D/b))=O(D(j+1)/2^j)$. Summing costs $O(D)$ since $\sum_{j\ge0}(j+1)2^{-j}=4$. Thus all the subset splits together have only $2^{O(D)}$ leaves. The product rule uses union because any set of size at most $2b$ splits into two sets of size at most $b$, and union commutes with the group action.

3. **Terminal problem.** At size at most one intersect the entry of the empty subset with the answer for the singleton rows. The empty subset is itself a row and its entry may restrict the answer. A problem with no rows imposes no condition and returns $H$. This also treats $D=0$.

   For singleton rows on equally sized point sets of size $v$, split the source in half. Try every image of the first half and intersect the answers on the two parts. At a single point intersect the entry with the actual point transporter. At an internal node ternary closure follows by tracking each point along the three maps as in step 1. Combine by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets). A path encounters at most $2^v$ target choices at a node of size $v$, then two child problems of size at most $\lceil v/2\rceil$. The sum of these sizes along a path is $O(D+1)$, so the tree costs $2^{O(D+1)}$ intersections.

4. **Restriction and sizes.** Apply the product rule twice for three coordinates, using at most $4^D$ pairs of subsets per outer table. To extend from an invariant family, fill entries entirely outside it by $H$ and mixed entries by the empty set. Compress generators at each merge by [sift](../1_groups/1_presentations.md#1_groups/1_presentations::lem::sift). Thus the local time has a polynomial input factor independent of the depth. $\blacksquare$
