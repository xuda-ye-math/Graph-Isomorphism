---
namespace: 11_bounds/4_intersection
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../4_tables/4_match.md
  - ../7_vectors/5_entries.md
  - ../8_restriction/1_tables.md
  - ../10_abelian/1_projections.md
  - 1_local.md
  - 2_linear.md
  - 3_small.md
---

# A single cut and the faithful recurrence

Two estimates now determine the size of a recursive call. The top permutation group will cost the **square** of its log order. At one terminal block we can use the degree of a genuine permutation action. If we cut when a block first has size at most $s^\alpha$, these costs have powers $2(1-\alpha)$ and $\alpha$ of $s$ up to powers of $d$ and $\log(s+2)$. They agree at $\alpha=2/3$.

## Choosing the blocks

<a id="11_bounds/4_intersection::lem::cut"></a>`lem::cut` << [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Lemma (Cutting all orbits).**
Let $H\le S_s$ belong to $\widehat\Gamma_d$ with $s\ge2$. Put $x=\log(s+2)$. In polynomial time on its permutation data one can construct an invariant partition $\mathcal B$ with
$$
        |\alpha|\le s^{2/3},\qquad
        \log |L_\alpha|\le s^{2/3}x,\qquad
        \log |P|\le 14\eta_d\,s^{1/3}(1+\log s)x ,
$$
where $P$ and $L_\alpha$ are as in [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover).

**Proof.**

1. **Construction.** Start with the orbits. Keep a block $\alpha$ as soon as $|\alpha|^3\le s^2$, including an entire orbit satisfying this test. On a larger block use [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks) for a primitive action of its setwise stabilizer on a proper subdivision. The stabilizer is transitive there. Indeed any map between two points of the same block preserves that block. Transport the subdivision to all blocks in its orbit. It is independent of transporter choice by invariance under the stabilizer. Each subdivision at least halves the size, so all levels together have polynomial size.

2. **Log order.** The bound on $L_\alpha$ follows from $|\alpha|!$. At a fixed depth the blocks still to be subdivided are disjoint and each has size greater than $s^{2/3}$. There are at most $s^{1/3}$ of them. The primitive image on the children of each has log order at most $14\eta_d x$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section), [parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters) and [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive).

   Start at $H$ and successively fix every node at each depth, retaining terminal blocks on later levels. Each successive quotient embeds in the product of the child images at that depth. The final kernel is exactly the kernel on terminal blocks since every earlier block is a union of terminal blocks. Summing log orders over at most $1+\log s$ levels gives the claim. In particular the number of terminal blocks need not be small. $\blacksquare$

---

<a id="11_bounds/4_intersection::lem::candidates"></a>`lem::candidates` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request), [11_bounds/1_local::def::local](1_local.md#11_bounds/1_local::def::local), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (Candidate degrees).**
Fix the ordinary implementation and the corresponding string bound of [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). At degree $s>d$, a faithful request in the sense of [faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request) has a reduction to at most $(s+2)^{O(1)}$ faithful requests. For an absolute constant $C$, each degree $v$ satisfies
$$
                    v\le s^{2/3}(d+2)^C(1+\log(s+2))^C .
$$
The cost apart from these requests is $2^{O(\mathsf F(d))}(s+2)^{O(1)}$.

**Proof.**

1. **Separate the two coordinates.** Apply [cut](#11_bounds/4_intersection::lem::cut) and [localization](1_local.md#11_bounds/1_local::prop::localization) with $N=(s+2)^{O(1)}$. Put $\sigma=\mathfrak s(d,N)$. In each short request take full preimages of both operands in the defining subgroup. Regard these cosets as cosets inside
   $$
                       (P\times B\times Z)\wr W
   $$
   by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), for $B$ of [local](1_local.md#11_bounds/1_local::def::local). Use [paired](../2_groups/3_services.md#2_groups/3_services::lem::paired) with $P$ first and $B\times Z$ second. Keep the paired answer of the first calculation when imposing the second. The two projected outer permutations are the same. All groups used are in $\widehat\Gamma_d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Since $d<s$, each request has $q\le(d+2)^{O(1)}$ positions and total length at most $(\mathfrak q_d(s+2))^{O(1)}$. By [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) the short scale of that length is at most $\sigma^{O(1)}$.

2. **Top intersection.** First intersect in $P\wr W$. With $x=\log(s+2)$,
   $$
     \begin{aligned}
        \ell&=\lceil\log |P\wr W|\rceil\\
             &\le 1+q\log|P|+q\log(q+1)
                    \le s^{1/3}\sigma^{O(1)}
     \end{aligned}
   $$
   by [cut](#11_bounds/4_intersection::lem::cut) and $\eta_d\le(d+2)^2$. Apply [small](3_small.md#11_bounds/3_small::thm::small). Its faithful requests have degree at most $(1+\ell)^2\sigma^{O(1)}\le s^{2/3}\sigma^{O(1)}$. The original action of $P$ may use all terminal blocks. That degree is used in preparing the calls and lifting the replies only.

3. **Local diagonal.** By [cut](#11_bounds/4_intersection::lem::cut) and [local](1_local.md#11_bounds/1_local::def::local), every local group $B$ has a faithful domain of degree at most $s^{2/3}\sigma^{O(1)}$. For $B_D$ this uses $r\le 2\log |L_\alpha|$ and the compact action. The second test is on the image of the retained pair coset in $((B\times Z)\wr W)^2$. Use the diagonal part of [actions](2_linear.md#11_bounds/2_linear::lem::actions) with two disjoint copies. The degree is at most
   $$
           2q(\deg B+\deg Z+1)\le s^{2/3}\sigma^{O(1)}.
   $$
   Include one point in each block to see its outer permutation. Return inside the paired coset and then project back to the requested section.

4. **Counts.** There are $(s+2)^{O(1)}$ short requests. Each gives at most $(d+\ell+2)^{O(1)}$ top requests and one local diagonal. Since $\ell$ is polynomial in $s+2$, this gives the required count. In particular a factor $\mathfrak q_d$ in the length of a record never enters the count. The fixed number of substitutions and the returning lifts fit the local bound by [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). Compress every faithful request as in [faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request). This proves the displayed estimate. $\blacksquare$

---

## Selecting the recursive calls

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
   Otherwise solve it directly on its faithful domain. These are integer tests independent of all the implicit constants. Successive recursive degrees strictly decrease. Correctness by induction follows from the full answer and pullback rules in [candidates](#11_bounds/4_intersection::lem::candidates).

2. **Price of a rejected child.** Write $x=\log(s+2)$. Failure of the recursion test implies $v>s^{3/4}$ and therefore
   $$
                     \tfrac{1}{12}\log s
                       \le C r_d+C\log(1+x).
   $$
   For $s\ge2$ we have $x\le1+\log s$. By [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb), $C\log(1+x)\le x/24+C'$ with an absolute $C'$. Hence $(x-1)/12\le Cr_d+x/24+C'$ and $x=O(r_d)$. The degree bound of [candidates](#11_bounds/4_intersection::lem::candidates) now gives $\log(v+2)=O(r_d)$. Apply [binary](../2_groups/1_presentations.md#2_groups/1_presentations::lem::binary) on the diagonal with [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Even on $v^2$ points the exponent is $O(r_d^\nu)=O(\mathsf F(d))$. Thus all rejected candidates are paid for at their parent, using the polynomial count of [candidates](#11_bounds/4_intersection::lem::candidates).

3. **All paths.** Let $s_0$ be the root degree and $L=\log(s_0+2)$. At an internal vertex of degree $s_i$ the number of actual recursive children is at most $(s_i+2)^{C_1}$ for a fixed $C_1$. Charge $C_1\log(s_i+2)$ to an edge out of this vertex. Consecutive internal degrees satisfy $\log s_{i+1}\le(3/4)\log s_i$ and each is at least two. Consequently
   $$
            \sum_{i\ {\rm internal}}\log(s_i+2)
                    \le 2L\sum_{j\ge0}(3/4)^j=8L.
   $$
   The depth is at most $1+8L$. Share weight equally among actual children. By [tree](../1_model/2_machine.md#1_model/2_machine::lem::tree) the number of visits is at most $(2+8L)2^{8C_1L}=(s_0+2)^{O(1)}$. This counts occurrences on the realized tree even if the next request depends on earlier answers. The path sum uses only the logarithms of the counts. No local time allowance enters it.

4. **Total cost.** Each visit costs at most $2^{O(\mathsf F(d))}(s_0+2)^{O(1)}$ apart from the children. Fresh records as in [faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request) ensure this bound at all depths. Multiplying by the visit count proves the result. The factor involving the ordinary routine enters this final multiplication once. $\blacksquare$

---

<a id="11_bounds/4_intersection::cor::quotient"></a>`cor::quotient` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Corollary (Arbitrary permutation quotients).**
With the given ordinary implementation, internal intersection and compatible-table matching on explicit actions of groups in $\widehat\Gamma_d$ take
$$
                          2^{O(\mathsf F(d))}N^{O(1)}
$$
charged operations. On a presentation $\pi:Y\to G$ with arbitrary denominator, report emptiness or return a lift of a representative $z$ and compressed generators of $\pi^{-1}(K)$ for the answer $Kz$.

**Proof.**
For a quotient $G$ use [small](3_small.md#11_bounds/3_small::thm::small) with $\log|G|\le N^2$ by the cover degree. The new faithful degrees are polynomial in $d+2,N$ and the number of calls is polynomial in $N$. Use [faithful](#11_bounds/4_intersection::thm::faithful) on each. Retain all the original maps and denominators for returning the full answer.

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

Use [mixed](../7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed) in [ordinary](../7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary) with $\mathsf F(t)=r_t^2$. The permutation sources required by [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) are supplied by [moving](../10_abelian/1_projections.md#10_abelian/1_projections::lem::moving) for every nonempty row set, and by [paired_source](3_small.md#11_bounds/3_small::lem::paired_source) when the paired coset is tested on a chief factor. Use [square_strings](../2_groups/1_presentations.md#2_groups/1_presentations::cor::square_strings) for the short domains. Thus [quotient](#11_bounds/4_intersection::cor::quotient) applies with $\nu=2$ and gives the assertion for intersections and tables.

Let $a,b$ be strings on $\Lambda$. For each $i\in\Lambda$ use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to compute $G_i$ and representatives $z_{ij}$ with $i^{z_{ij}}=j$ throughout the orbit of $i$. For reachable $j$ with $a_i=b_j$ keep the full entry $G_i z_{ij}$, leaving every other entry empty.

This is the string case of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). A match is exactly an element $g$ with $a_i=b_{i^g}$ for every $i$. The table has polynomial length in $N$. For $\Lambda=\varnothing$ return the whole group.

By [solution_coset](../2_groups/1_presentations.md#2_groups/1_presentations::lem::solution_coset) a nonempty table answer $S$ has $K=Sz^{-1}$ for any $z\in S$. For strings and $h\in G$,
$$
          h\in K\quad\Longleftrightarrow\quad hz\in S
            \quad\Longleftrightarrow\quad
              a_i=b_{(i^h)^z}=a_{i^h}\quad\text{for all } i\in\Lambda.
$$
Thus $K$ is the source stabilizer and contains the action kernel. General table entries can distinguish elements inducing the same row permutation, so we keep the entries in $G$ throughout. In every case [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) retains the full preimage on the cover. Applying [realization](../1_model/2_machine.md#1_model/2_machine::lem::realization) once to the completed calculation preserves the bound. $\blacksquare$
