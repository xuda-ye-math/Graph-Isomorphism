---
namespace: 10_bounds/4_intersection
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../1_groups/3_services.md
  - ../3_tables/2_wreath.md
  - 2_reduction.md
  - 3_small.md
---

# Descent in faithful permutation degree

For a faithful action of degree $s$ above the stopping threshold, cut the orbits into terminal blocks. The first reduction bounds the logarithmic orders of its requests. The second converts these bounds to faithful degrees. Recurse only on degrees at most $s^{3/4}$ and solve larger candidates directly.

During any fixed number of substitutions, use a common upper bound $N_1=CP^a(N+2)^b\ge N$ for the first set of records and proceed in the same way at the next substitution. The constants are absolute. Then $\log N_1=O(1+\log P+\log N)$, and bounds in terms of the original $N$ remain valid with $N_1$ even on a shorter record.

A recursive faithful call starts afresh. Share the degree parameter $d$ throughout the computation. On $v$ points send the ambient group, the two subgroups and their representatives, using $O((v+2)^3\log(v+2))$ bits after compression. All lifts, earlier covers and return maps stay with the parent.

A faithful request includes its permutation data explicitly. If a group first occurs as an image, the parent computes lifts of its compressed generators and saves the image kernel. Only the permutations in the faithful image enter the new request. On return a representative is lifted once, and the subgroup is lifted by the saved kernel and generator lifts. This convention prevents the input length at the next level from depending on the full path above it.

## From logarithmic order to permutation degree

<a id="10_bounds/4_intersection::lem::trivial"></a>`lem::trivial` << [10_bounds/2_reduction::def::pass](2_reduction.md#10_bounds/2_reduction::def::pass), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (Trivial initial top).**
For a permutation quotient $G\in\widehat\Gamma_d$ with $\log|G|\le l$, internal intersection reduces to internal intersections in faithfully given groups of the same class with permutation degree at most
$$
                P^{O(1)}(1+l)(1+\log N)^{O(1)} .
$$
The work outside these new requests and their number satisfy the two estimates of [pass](2_reduction.md#10_bounds/2_reduction::prop::pass). Each new input has length polynomial in its own permutation degree plus two.

**Proof.**

1. **Top projection.** Use a single kernel factor $G$ over a trivial top. Then $M_0\le l$. For each request in [pass](2_reduction.md#10_bounds/2_reduction::def::pass) take full preimages and apply [paired](../1_groups/3_services.md#1_groups/3_services::lem::paired) with the two bases $J$ and $B\times Z$. By [data](2_reduction.md#10_bounds/2_reduction::lem::data) the group $J$ has small log order after removing its supplied cyclic normal subgroup. Hence the first intersection in $J\wr S_q$ is solved by [small](3_small.md#10_bounds/3_small::thm::small).

2. **Paired intersection.** The second test uses one ordinary intersection in the square of $(B\times Z)\wr S_q$. It keeps the correlation of the projected coset of agreeing pairs. The degree of a faithful domain for this square is at most

   $$
                    2q\bigl(O(l)P^{512}
                         + P^{O(1)}(1+\log N)^{O(1)}+1\bigr)
   $$

   by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) and the position bound. All groups involved belong to the required class. Pass just the compressed image coset and the diagonal, with generators on this faithful domain. Maps and lifts for returning the answer stay in the calling procedure.

   In the second request the group square acts faithfully on **two disjoint copies** of one faithful domain. If that domain has $v$ points this uses $2v$ points. The Cartesian square used for a binary-string diagonal test is introduced only inside the direct small-domain solver. Charging that Cartesian square as the degree of the next recursive group would lose the linear dependence on $1+l$.

3. **Total cost.** There is at most one such new request for each request of the structural reduction. Solving each $J$ projection costs $F_d^{O(1)}N^{O(1)}$ and the projection preparation is polynomial in $P,N$. Their total fits the cost estimates since $P^{O(1)}\le F_d^{O(1)}$. $\blacksquare$

---

<a id="10_bounds/4_intersection::lem::cut"></a>`lem::cut` << [10_bounds/2_reduction::def::pass](2_reduction.md#10_bounds/2_reduction::def::pass)

**Lemma (Cutting all orbits of a faithful action).**
Let $G\le S_s$ belong to $\widehat\Gamma_d$, with $s\ge2$, and write $x=\log(s+2)$. There is a single ordinary task with a faithful embedding of $G$, compressed size polynomial in $s+2$, and
$$
             \log |Q|=O(\eta\sqrt{s}\,x^2),\qquad
             M_0\le \sqrt{s}\,x .
$$
Its solution on the embedded cosets gives the original intersection.

**Proof.**

1. **Terminal blocks.** On every orbit build a tree of primitive block actions using [blocks](../1_groups/1_presentations.md#1_groups/1_presentations::lem::blocks). Stop when the current block first has size at most $\sqrt{s}$. An orbit already below the threshold is itself a terminal block. All subdivisions are transported along the group, so the terminal blocks form an invariant partition even when their sizes differ.

2. **Local groups.** Let $G'$ be the kernel on terminal blocks and $Q=G/G'$. Each internal block has more than $\sqrt{s}$ points. At most $\sqrt{s}$ such blocks occur at any depth, and paths have length at most $\log s$. The primitive image on the children of a block has log order at most $14\eta x$ by [primitive](../1_groups/2_sections.md#1_groups/2_sections::lem::primitive). The successive kernels on one level act through the product of the child images at that level. Their combined kernel is $G'$, giving the first estimate. For a terminal block $D$, the image $G_D$ of $G'$ on its points satisfies $\log|G_D|\le\sqrt{s}\,x$ directly.

   To make the top count explicit, let the subgroup after level $i$ fix all nodes seen so far, retaining terminal blocks at subsequent levels. Its map on the children of the still internal nodes has kernel the next subgroup. At a fixed depth those internal nodes are disjoint and each contains more than $\sqrt{s}$ points, so their number is at most $\sqrt{s}$. Along every branch each proper block subdivision at least halves the block size. Consequently

   $$
           \log|Q|\le (1+\log s)\sqrt{s}\,14\eta x
                           =O(\eta\sqrt{s}\,x^2).
   $$

   For a local block of size $k\le\sqrt{s}$, use $\log(k!)\le k\log k\le \sqrt{s}\,x$.

3. **Embedding.** Retain the joint top and original action of $G$. Add the groups $G_D$ independently on their own domains with trivial top. The joint action normalizes their product. Its own top kernel is contained in this product, so the resulting top kernel is exactly the product.

   Use the action on the family of terminal blocks as top and a second copy of the original points for the local parts. The pointwise condition holds there. Trivial factors can be dropped, retaining the top. The joint original image remains faithful, since every element in its kernel fixes the terminal blocks and is trivial on each of them.

   For the group class, $Q$ and the $G_D$ are sections of $G$. Apply [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section) to their product kernel and its extension by $Q$. The two input cosets are kept inside the original joint image. Thus equality in the enlarged ambient group is equality of two original elements, and the solution can be taken back by the inverse of the embedding. $\blacksquare$

---

## Recurrence and pullback

<a id="10_bounds/4_intersection::thm::faithful"></a>`thm::faithful` << [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Theorem (Faithful action recurrence).**
For fixed $d$ let $F(s)$ be the worst time for a compressed internal intersection on at most $s$ faithful points in $\widehat\Gamma_d$. There is a deterministic algorithm with
$$
                    F(s)\le F_d^{O(1)}(s+2)^{O(1)} .
$$

**Proof.**

1. **Stopping rule.** Take $x=\log(s+2)$. If $s\le 1$ the group is trivial. If $s+2\le P$, equivalently $x\le r^2$, solve the intersection by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) in $F_d^{O(1)}$ time. At larger degrees make the two reductions below, checking the degree of each proposed recursive call.

2. **First reduction.** Apply [cut](#10_bounds/4_intersection::lem::cut) and [pass](2_reduction.md#10_bounds/2_reduction::prop::pass). Use the full ambient group of each request. The common length bound $N_1$ for these inputs and the log order $l$ of each such group satisfy

   $$
              N_1\le P^{O(1)}(s+2)^{O(1)},\qquad
              l\le P^{O(1)}\sqrt{s}\,(1+x)^{O(1)}
   $$

   by the following estimates. The top estimate of [data](2_reduction.md#10_bounds/2_reduction::lem::data) gives the second bound for $J$. Each local group has log order at most $M_0(2\eta+\log(M_0+2))$ by its automorphism and position action. The faithful degree of $Z$ is at most $P^{O(1)}(1+x)^{O(1)}$, which also bounds its log order upon increasing the absolute exponents. A wreath lift multiplies the sum of log orders by $q\le d$ and adds at most $d\log d$.

   In detail $M_0\le\sqrt{s}\,x$ implies $\log(M_0+2)=O(1+x)$. Also $d,\eta\le P^{O(1)}$. The term $\log|Q|$ is at most $O(\eta\sqrt{s}\,x^2)$ and $\log N=O(1+x)$ at the start of this faithful call. Thus each summand, even after multiplication by $q$, fits the claimed bound with only one factor $\sqrt{s}$. For a faithful action on $z$ points the log order estimate for $Z$ uses $\log(z!)\le z\log(z+1)$.

3. **Second reduction.** Apply [trivial](#10_bounds/4_intersection::lem::trivial) to each such request. Each resulting faithful domain has degree at most

   $$
                           P^{O(1)}\sqrt{s}\,(1+x)^{O(1)} .
   $$

   On such a domain of degree $v$ recurse only if $v^4\le s^3$. Otherwise use [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) directly on that domain. Indeed, $v>s^{3/4}$ implies

   $$
          \tfrac14\log s\le C_1r^2+C_2\log(1+x)+C_3
   $$

   for absolute constants. For $s\ge2$ we have $x\le1+\log s$. Apply [absorb](../1_groups/1_presentations.md#1_groups/1_presentations::lem::absorb) with the constant $8C_2$ to bound $C_2\log(1+x)$ by $x/8+C_4$ for an absolute $C_4$. Hence

   $$
        \frac{x-1}{4}\le C_1 r^2+\frac{x}{8}+C_3+C_4 ,
        \qquad x=O(r^2).
   $$

   The degree bound now gives $\log(v+2)=O(r^2)$ and $v=P^{O(1)}$, so the direct computation costs $F_d^{O(1)}$. Both stopping tests use integer comparisons and require no knowledge of the constants in the estimates.

   Above the threshold, the two substitutions give

   $$
            F(s)\le F_d^{O(1)}(s+2)^{O(1)}
                     + P^{O(1)}(s+2)^{O(1)} F(\lfloor s^{3/4}\rfloor).
   $$

   The second reduction is applied only to requests of the first. Its outside work is added once per request. Its request count depends on $P,N_1$ and is independent of the mixed work. Also $P^{O(1)}\le F_d^{O(1)}$, so substituting $N_1$ in the additive term has the asserted cost. Pulling back answers uses only the compressed lists of the parent.

   The distinction in the recurrence is essential. The factor on $F(\lfloor s^{3/4}\rfloor)$ counts requests. All direct work at the node, including the solutions of its rejected large-degree candidates by the small-domain solver, is in the additive term. No child inherits that additive factor in its own request count.

4. **Tree bound.** At each nonterminal node of actual degree $s_i$ we have $P<s_i+2$, so its number of recursive children is at most $(s_i+2)^a$ for some absolute $a$. Along a path $\log s_{i+1}\le(3/4)\log s_i$ whenever both nodes are nonterminal, by the integer recursion test. Since $s_i\ge2$,

   $$
       \sum_{i\ {\rm nonterminal}}\log(s_i+2)
         \le 2\sum_{i\ {\rm nonterminal}}\log s_i
         \le 2\log s\sum_{j\ge0}(3/4)^j=8\log s .
   $$

   Start the root with weight one and share each node's weight equally among its recursive children when it has any. Every leaf gets at least $2^{-8a\log s}$ and the leaf weights sum to one. The number of leaves is therefore polynomial in $s+2$ with an absolute exponent. The depth is at most one plus the number of strict integer decreases, so multiplying the leaf bound by the depth plus one also bounds the node count.

   Each node contributes at most $F_d^{O(1)}(s+2)^{O(1)}$ local work, including terminal nodes. Sum this over the polynomially many nodes. The exponential factor in $d$ is paid in this sum, which proves the theorem. $\blacksquare$

---

<a id="10_bounds/4_intersection::cor::quotient"></a>`cor::quotient` << [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes), [1_groups/3_services::def::wreath](../1_groups/3_services.md#1_groups/3_services::def::wreath), [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Corollary (Arbitrary permutation quotients).**
Internal intersection and compatible-table matching on explicit actions of groups in $\widehat\Gamma_d$ have deterministic time bound $F_d^{O(1)}N^{O(1)}$. The permutation cover may have arbitrary denominator.

**Proof.**
For internal intersection use [trivial](#10_bounds/4_intersection::lem::trivial) with $\log|G|\le N^2$ and then [faithful](#10_bounds/4_intersection::thm::faithful). All child domains have size $P^{O(1)}N^{O(1)}$. The outside work and the sum of the faithful costs are bounded by $F_d^{O(1)}N^{O(1)}$ because $P^{O(1)}\le F_d^{O(1)}$. This includes the full preimage calculations, even if the denominator is outside the class.

For tables apply [tables](../3_tables/2_wreath.md#3_tables/2_wreath::thm::tables) once and use this intersection algorithm on the full short groups. They are in $\widehat\Gamma_d$ by [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section). The requests and their lengths are bounded by $P^{O(1)}N^{O(1)}$. The table algorithm returns an entire coset, so the pullbacks can keep a representative and generators of the full subgroup of solutions. $\blacksquare$
