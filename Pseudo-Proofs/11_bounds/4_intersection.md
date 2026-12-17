---
namespace: 11_bounds/4_intersection
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../4_tables/4_match.md
  - ../7_vectors/5_entries.md
  - 2_reduction.md
  - 3_small.md
---

# Descent in faithful permutation degree

Fix an ordinary transport implementation as in [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle). For a faithful action of degree $s$ above the stopping threshold, cut the orbits into terminal blocks. The first reduction bounds the logarithmic orders of its requests. The second converts these bounds to faithful degrees. Recurse only on degrees at most $s^{3/4}$ and solve larger candidates directly.

During any fixed number of substitutions, use a common upper bound $N_1=C\mathfrak{q}_d^a(N+2)^b\ge N$ for the first set of records and proceed in the same way at the next substitution. The constants are absolute. Then $\log N_1=O(1+\log \mathfrak{q}_d+\log N)$, and bounds in terms of the original $N$ remain valid with $N_1$ even on a shorter record.

A recursive faithful call starts afresh. Its size measure includes $d$ by value. The following length convention describes only the permutation data. Share the degree parameter $d$ throughout the computation. On $v$ points send the ambient group, the two subgroups and their representatives, using $O((v+2)^3\log(v+2))$ bits after compression. All lifts, earlier covers and return maps stay with the parent.

A faithful request includes its permutation data explicitly. If a group first occurs as an image, the parent computes lifts of its compressed generators and saves the image kernel. Only the permutations in the faithful image enter the new request. On return a representative is lifted once, and the subgroup is lifted by the saved kernel and generator lifts. This convention prevents the input length at the next level from depending on the full path above it.

## From logarithmic order to permutation degree

<a id="11_bounds/4_intersection::lem::trivial"></a>`lem::trivial` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [11_bounds/2_reduction::def::pass](2_reduction.md#11_bounds/2_reduction::def::pass), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Trivial initial top).**
For a permutation quotient $G\in\widehat\Gamma_d$ with $\log|G|\le\ell$, internal intersection reduces to internal intersections in faithfully given groups of the same class with permutation degree at most
$$
                (1+\ell)\mathfrak{s}(d,N)^{O(1)} .
$$
The work outside these new requests is $2^{O(\mathsf F(d))}N^{O(1)}$. Their number is at most $b_0^{O(1)}$ where $b_0$ is the maximum of $16,d$ and the original cover degree. The permutation data sent to each new call have length polynomial in its own degree plus two.

**Proof.**

1. **Top projection.** Read the cosets and recompress the generators of the cover group, both operands and the denominator on the given cover. This takes polynomial work in $N$. Present this same permutation quotient with a single kernel factor $G$ over a trivial top. Keep the original presentation for the return. The new arrays have size $b_0^{O(1)}$ by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). Then $M_0\le\ell$. For each request in [pass](2_reduction.md#11_bounds/2_reduction::def::pass) take full preimages and apply [paired](../2_groups/3_services.md#2_groups/3_services::lem::paired) with the two bases $J$ and $B\times Z$. By [data](2_reduction.md#11_bounds/2_reduction::lem::data) the group $J$ has small log order after removing its supplied cyclic normal subgroup. Hence the first intersection in $J\wr W$ is solved by [small](3_small.md#11_bounds/3_small::thm::small).

2. **Paired intersection.** The second test uses one ordinary intersection in the square of $(B\times Z)\wr W$. It keeps the correlation of the projected coset of agreeing pairs. The degree of a faithful domain for this square is at most

   $$
                    2q\bigl(\deg B+\deg Z+1\bigr)
                     \le (1+\ell)\mathfrak{s}(d,N)^{O(1)}
   $$

   by [data](2_reduction.md#11_bounds/2_reduction::lem::data), $M_0\le\ell$ and $q\le(d+2)^{O(1)}$. The extra point in each block makes the outer permutation visible in every case. All groups involved belong to the required class. Pass just the compressed image coset and the diagonal, with generators on this faithful domain. Maps and lifts for returning the answer stay in the calling procedure.

   In the second request the group square acts faithfully on **two disjoint copies** of one faithful domain. If that domain has $v$ points this uses $2v$ points. The Cartesian square used for a binary-string diagonal test is introduced only inside the direct small-domain solver. Charging that Cartesian square as the degree of the next recursive group would lose the linear dependence on $1+\ell$.

3. **Total cost.** By [pass](2_reduction.md#11_bounds/2_reduction::prop::pass) there are at most $b_0^{O(1)}$ requests before this substitution and at most one new faithful call for each. By [small](3_small.md#11_bounds/3_small::thm::small), solving each $J$ projection costs $2^{O(\mathsf F(d))}N^{O(1)}$ with the enlarged record bound. All preparatory maps and returning lifts cost polynomial time in $\mathfrak q_d,N$. Summing these costs as in [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) proves the estimates. $\blacksquare$

---

<a id="11_bounds/4_intersection::lem::cut"></a>`lem::cut` << [11_bounds/2_reduction::def::pass](2_reduction.md#11_bounds/2_reduction::def::pass)

**Lemma (Cutting all orbits of a faithful action).**
Let $G\le S_s$ belong to $\widehat\Gamma_d$, with $s\ge2$, and write $x=\log(s+2)$. There is a single ordinary task with a faithful embedding of $G$, compressed size polynomial in $s+2$, and
$$
             \log |Q|=O(\eta\sqrt{s}\,x^2),\qquad
             M_0\le \sqrt{s}\,x .
$$
Its solution on the embedded cosets gives the original intersection.

**Proof.**

1. **Terminal blocks.** On every orbit build a tree of primitive block actions using [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks). Stop when the current block first has size at most $\sqrt{s}$. An orbit already below the threshold is itself a terminal block. All subdivisions are transported along the group, so the terminal blocks form an invariant partition even when their sizes differ.

2. **Local groups.** Let $G'$ be the kernel on terminal blocks and $Q=G/G'$. Each internal block has more than $\sqrt{s}$ points. At most $\sqrt{s}$ such blocks occur at any depth, and paths have length at most $\log s$. The primitive image on the children of a block has log order at most $14\eta x$ by [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive). The successive kernels on one level act through the product of the child images at that level. Their combined kernel is $G'$, giving the first estimate. For a terminal block $D$, the image $G_D$ of $G'$ on its points satisfies $\log|G_D|\le\sqrt{s}\,x$ directly.

   To make the top count explicit, let the subgroup after level $i$ fix all nodes seen so far, retaining terminal blocks at subsequent levels. Its map on the children of the still internal nodes has kernel the next subgroup. At a fixed depth those internal nodes are disjoint and each contains more than $\sqrt{s}$ points, so their number is at most $\sqrt{s}$. Along every branch each proper block subdivision at least halves the block size. Consequently

   $$
           \log|Q|\le (1+\log s)\sqrt{s}\,14\eta x
                           =O(\eta\sqrt{s}\,x^2).
   $$

   For a local block of size $k\le\sqrt{s}$, use $\log(k!)\le k\log k\le \sqrt{s}\,x$.

3. **Embedding.** Retain the joint top and original action of $G$. Add the groups $G_D$ independently on their own domains with trivial top. The joint action normalizes their product. Its own top kernel is contained in this product, so the resulting top kernel is exactly the product.

   Use the action on the family of terminal blocks as top and a second copy of the original points for the local parts. The pointwise condition holds there. Trivial factors can be dropped, retaining the top. The joint original image remains faithful, since every element in its kernel fixes the terminal blocks and is trivial on each of them.

   For the group class, $Q$ and the $G_D$ are sections of $G$. Apply [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) to their product kernel and its extension by $Q$. The two input cosets are kept inside the original joint image. Thus equality in the enlarged ambient group is equality of two original elements, and the solution can be taken back by the inverse of the embedding. $\blacksquare$

---

## Two successive reductions

<a id="11_bounds/4_intersection::lem::candidates"></a>`lem::candidates` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [11_bounds/2_reduction::def::pass](2_reduction.md#11_bounds/2_reduction::def::pass)

**Lemma (Candidate degrees).**
At faithful degree $s>d$ put $x=\log(s+2)$. Two successive structural reductions leave at most
$$
                   (s+2)^{O(1)}
$$
faithful intersection requests. For an absolute constant $C$ every resulting degree $v$ satisfies
$$
                   v\le(d+2)^C\sqrt{s}\,(1+x)^C .
$$
The cost apart from these requests is $2^{O(\mathsf F(d))}(s+2)^{O(1)}$.

**Proof.**

1. **Order after the first reduction.** Use [cut](#11_bounds/4_intersection::lem::cut) followed by [pass](2_reduction.md#11_bounds/2_reduction::prop::pass). Here $N=(s+2)^{O(1)}$ since $d<s$. Keep the bound $N_1\le(\mathfrak q_d(s+2))^{O(1)}$ for the full records of the first set of requests. The degree of each presenting cover has the smaller bound $(s+2)^{O(1)}$ by [data](2_reduction.md#11_bounds/2_reduction::lem::data). The second structural count will use this degree. For the whole ambient group of one such request write
   $$
       \ell=\log|(J\times B\times Z)\wr W|
                  =q(\log|J|+\log|B|+\log|Z|)+\log|W|.
   $$
   By [data](2_reduction.md#11_bounds/2_reduction::lem::data) the contribution of $J$ before multiplying by $q$ is at most
   $$
                O(\eta\sqrt s\,x^2)+M_0+(d+2+x)^{O(1)},
                    \qquad M_0\le\sqrt s\,x .
   $$
   For each of the boundedly many local factors of $B$ the log order is at most $M_0(2\eta+\log(M_0+2))$. Indeed the local automorphism group has order at most $|T|^2$ by [GK](../references.md#references::ref::GK) and the position permutations contribute at most a factorial. The faithful action of $Z$ has degree $z\le(d+2+x)^{O(1)}$, so $\log|Z|\le z\log(z+1)$. Using $\eta=\eta_d\le(d+2)^2$, $q\le(d+2)^{O(1)}$ and $\log|W|\le q\log(q+1)$ gives
   $$
                      1+\ell\le(d+2)^{O(1)}\sqrt s\,(1+x)^{O(1)} .
   $$

2. **Degree after the second reduction.** By [data](2_reduction.md#11_bounds/2_reduction::lem::data) the first short ambient group has a cover of degree $(s+2)^{O(1)}$, on the copies of the top cover, compact local domains, auxiliary points and block labels. For a request made in a section take the full preimages of the two cosets in its defining subgroup. These are cosets in that ambient group. In particular the request is an ordinary intersection, even if the two subgroups satisfy extra correlations among their coordinates.

   Recompress both cosets and the ambient quotient on this cover. Let $b_1$ be the maximum of its degree, $d$ and $16$. The input to [trivial](#11_bounds/4_intersection::lem::trivial) now has size $b_1^{O(1)}$ with $b_1=(s+2)^{O(1)}$. Retain all section maps, old lifts and long records at the parent. Use the entire ambient group as a single kernel factor. The second reduction therefore has trivial initial top and local log order at most $\ell$. The resulting degree is bounded by
   $$
             (1+\ell)\mathfrak{s}(d,b_1)^{O(1)}
                 \le(d+2)^C\sqrt{s}\,(1+x)^C.
   $$
   The first factor enters linearly because the paired group acts on a disjoint union.

3. **Counts.** The first reduction uses $(s+2)^{O(1)}$ requests by [pass](2_reduction.md#11_bounds/2_reduction::prop::pass). Each gets a second reduction at scale $b_1$, so by [trivial](#11_bounds/4_intersection::lem::trivial) there are at most $b_1^{O(1)}$ faithful candidates for that request. The product is polynomial in $s+2$. Charging the second count to the length $N_1$ of a saved record would lose this conclusion. The fixed number of substitutions and all return operations fit the time allowance by [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). $\blacksquare$

---

<a id="11_bounds/4_intersection::thm::faithful"></a>`thm::faithful` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Theorem (Faithful action recurrence).**
Fix the ordinary implementation with local exponent $\mathsf F$ and the degree parameter $d$. Let $\mathsf R_{d,\mathsf F}(s)$ denote the worst time of the following algorithm on a compressed internal intersection with at most $s$ faithful points in $\widehat\Gamma_d$. Then
$$
             \mathsf R_{d,\mathsf F}(s)\le 2^{O(\mathsf F(d))}(s+2)^{O(1)} .
$$
The polynomial exponent is independent of $d$.

**Proof.**

1. **Stopping and descent.** At actual degree $s\le d$ solve directly by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic), including the trivial group for $s\le1$. For $s>d$ use [candidates](#11_bounds/4_intersection::lem::candidates). For each proposed child of degree $v$ recurse exactly when
   $$
                                  v^4\le s^3 .
   $$
   Otherwise solve it directly on its faithful domain. These are integer tests independent of all the implicit constants. Successive recursive degrees strictly decrease. Correctness by induction follows from the full answer and pullback rules at the two reductions.

2. **Price of a rejected child.** Write $x=\log(s+2)$. Failure of the recursion test implies $v>s^{3/4}$ and therefore
   $$
                     \tfrac14\log s
                       \le C r_d+C\log(1+x).
   $$
   For $s\ge2$ we have $x\le1+\log s$. By [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb), $C\log(1+x)\le x/8+C'$ with an absolute $C'$. Hence $(x-1)/4\le Cr_d+x/8+C'$ and $x=O(r_d)$. The degree bound of [candidates](#11_bounds/4_intersection::lem::candidates) now gives $\log(v+2)=O(r_d)$. Apply [binary](../2_groups/1_presentations.md#2_groups/1_presentations::lem::binary) on the diagonal with [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Even on $v^2$ points the exponent is $O(r_d^\nu)=O(\mathsf F(d))$. Thus all rejected candidates are paid for at their parent, using the polynomial count of [candidates](#11_bounds/4_intersection::lem::candidates).

3. **All paths.** Let $s_0$ be the root degree and $L=\log(s_0+2)$. At an internal vertex of degree $s_i$ the number of actual recursive children is at most $(s_i+2)^{C_1}$ for a fixed $C_1$. Charge $C_1\log(s_i+2)$ to an edge out of this vertex. Consecutive internal degrees satisfy $\log s_{i+1}\le(3/4)\log s_i$ and each is at least two. Consequently
   $$
            \sum_{i\ {\rm internal}}\log(s_i+2)
                    \le 2L\sum_{j\ge0}(3/4)^j=8L.
   $$
   The depth is at most $1+8L$. Share weight equally among actual children. By [tree](../1_model/2_machine.md#1_model/2_machine::lem::tree) the number of visits is at most $(2+8L)2^{8C_1L}=(s_0+2)^{O(1)}$. This counts occurrences on the realized tree even if the next request depends on earlier answers. The path sum uses only the logarithms of the counts. No local time allowance enters it.

4. **Total cost.** Each visit costs at most $2^{O(\mathsf F(d))}(s_0+2)^{O(1)}$ apart from the children. Fresh faithful records ensure this bound at all depths. Multiplying by the visit count proves the result. The factor involving the ordinary routine enters this final multiplication once. $\blacksquare$

---

<a id="11_bounds/4_intersection::cor::quotient"></a>`cor::quotient` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Corollary (Arbitrary permutation quotients).**
With the given ordinary implementation, internal intersection and compatible-table matching on explicit actions of groups in $\widehat\Gamma_d$ take
$$
                          2^{O(\mathsf F(d))}N^{O(1)}
$$
deterministic bit operations. The presenting permutation group may have an arbitrary denominator.

**Proof.**
For a quotient $G$ use [trivial](#11_bounds/4_intersection::lem::trivial) with $\log|G|\le N^2$ by the cover degree. The new faithful degrees are polynomial in $d+2,N$ and the number of calls is polynomial in $N$. Use [faithful](#11_bounds/4_intersection::thm::faithful) on each. Retain all the original maps and denominators for returning the full answer.

For a table apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) once. Each request lifts to the full short group by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). The base belongs to $\widehat\Gamma_d$. The top $W$ is also in this class by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), so [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) applies to the extension. When the number $q$ of blocks exceeds $d$, this uses the actual image supplied by the table construction.

A bound $q\le(d+2)^{O(1)}$ alone would not suffice for the full symmetric group. Use the intersection algorithm just proved. The request count is polynomial in $d$ and the row count. The record lengths are polynomial in $\mathfrak q_d,N$. Thus [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) gives the same time bound, with a compressed subgroup and one representative in every nonempty answer. $\blacksquare$

---

## Transport in explicit actions

<a id="11_bounds/4_intersection::cor::explicit"></a>`cor::explicit` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Corollary (Transport in explicit actions).**
Let $t\ge5$ and let $\pi:L\to G=L/D$ present a group $G\in\widehat\Gamma_t$. In $G$ one can compute internal coset intersections and, in any explicitly given finite action of $G$, solve compatible tables and transport strings of fixed colors. With $N$ as in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes) for $d=t$, including the entire input, the deterministic bit cost is
$$
                       2^{O(\log^2(t+2))}N^{O(1)}.
$$
The implied constants and the polynomial exponent are absolute. The answer is empty or a right coset $Kz$ in $G$, returned by a lift of $z$ and compressed generators of $\pi^{-1}(K)$. For strings $K$ is the full source stabilizer. No composition restriction is imposed on $D$.

**Proof.**

Use [mixed](../7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed) in [ordinary](../7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary) with $\mathsf F(t)=r_t^2$. The permutation sources required by [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) are supplied by [origin](2_reduction.md#11_bounds/2_reduction::prop::origin) in the structural reduction and by the two-copy section of [small](3_small.md#11_bounds/3_small::thm::small) in the small-order calculation. Use [square_strings](../2_groups/1_presentations.md#2_groups/1_presentations::cor::square_strings) for the short domains. Thus [quotient](#11_bounds/4_intersection::cor::quotient) applies with $\nu=2$ and gives the assertion for intersections and tables.

Let $a,b$ be strings on $\Lambda$. For each $i\in\Lambda$ use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to compute $G_i$ and representatives $z_{ij}$ with $i^{z_{ij}}=j$ throughout the orbit of $i$. For reachable $j$ with $a_i=b_j$ keep the full entry $G_i z_{ij}$, leaving every other entry empty.

This is the string case of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). A match is exactly an element $g$ with $a_i=b_{i^g}$ for every $i$. The table has polynomial length in $N$. For $\Lambda=\varnothing$ return the whole group.

By [solution_coset](../2_groups/1_presentations.md#2_groups/1_presentations::lem::solution_coset) a nonempty table answer $S$ has $K=Sz^{-1}$ for any $z\in S$. For strings and $h\in G$,
$$
          h\in K\quad\Longleftrightarrow\quad hz\in S
            \quad\Longleftrightarrow\quad
              a_i=b_{(i^h)^z}=a_{i^h}\quad\text{for all } i\in\Lambda.
$$
Thus $K$ is the source stabilizer and contains the action kernel. General table entries can distinguish elements inducing the same row permutation, so we keep the entries in $G$ throughout. In every case [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) retains the full preimage on the cover. Applying [realization](../1_model/2_machine.md#1_model/2_machine::lem::realization) once to the completed calculation preserves the bound. $\blacksquare$
