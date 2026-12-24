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

# A square-root cut and the faithful recurrence

An inexpensive preliminary reduction turns a quadratic bound in the logarithmic order into a linear one. It expands a fixed number of levels, always starting afresh on a compressed faithful input. In the main recursion we can therefore cut at the square root and send the two coordinates of a short request together. We count each occurrence before charging any of the work done inside it.

## Choosing the blocks

<a id="11_bounds/4_intersection::lem::cut"></a>`lem::cut` << [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Lemma (Cutting all orbits).**
Let $H\le S_s$ belong to $\widehat\Gamma_d$ with $s\ge2$. Put $x=\log(s+2)$ and choose $\theta\in\{1/2,2/3\}$. In polynomial time on its permutation data one can construct an invariant partition $\mathcal B$ with
$$
        |\alpha|\le s^\theta,\qquad
        \log |L_\alpha|\le s^\theta x,\qquad
        \log |P|\le 14\eta_d\,s^{1-\theta}(1+\log s)x ,
$$
where $P$ and $L_\alpha$ are as in [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover).

**Proof.**

1. **Construction.** Start with the orbits. Keep a block $\alpha$ as soon as $|\alpha|\le s^\theta$, testing $|\alpha|^2\le s$ or $|\alpha|^3\le s^2$ respectively, including an entire orbit satisfying this test. On a larger block use [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks) for a primitive action of its setwise stabilizer on a proper subdivision. The stabilizer is transitive there. Indeed any map between two points of the same block preserves that block. Transport the subdivision to all blocks in its orbit. It is independent of transporter choice by invariance under the stabilizer. Each subdivision at least halves the size, so all levels together have polynomial size.

2. **Log order.** The bound on $L_\alpha$ follows from $|\alpha|!$. At a fixed depth the blocks still to be subdivided are disjoint and each has size greater than $s^\theta$. There are at most $s^{1-\theta}$ of them. The primitive image on the children of each has log order at most $14\eta_d x$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section), [parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters) and [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive).

   Start at $H$ and successively fix every node at each depth, retaining terminal blocks on later levels. Each successive quotient embeds in the product of the child images at that depth. The final kernel is exactly the kernel on terminal blocks since every earlier block is a union of terminal blocks. Summing log orders over at most $1+\log s$ levels gives the claim. In particular the number of terminal blocks need not be small. $\blacksquare$

---

<a id="11_bounds/4_intersection::lem::preparation"></a>`lem::preparation` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request), [11_bounds/1_local::def::local](1_local.md#11_bounds/1_local::def::local), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (One preliminary reduction).**
Fix the ordinary implementation and the corresponding string bound of [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). At degree $s>d$, a faithful request in the sense of [faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request) has a reduction to at most $(s+2)^{O(1)}$ faithful requests. For an absolute constant $C$, each degree $v$ satisfies
$$
                    v\le s^{2/3}(d+2)^C(1+\log(s+2))^C .
$$
The cost apart from these requests is $2^{O(\mathsf F(d))}(s+2)^{O(1)}$.

**Proof.**

1. **Separate the two coordinates.** Apply [cut](#11_bounds/4_intersection::lem::cut) with $\theta=2/3$ and [localization](1_local.md#11_bounds/1_local::prop::localization) with $N=(s+2)^{O(1)}$. Put $\sigma=\mathfrak s(d,N)$. In each short request take full preimages of both operands in the defining subgroup. Regard these cosets as cosets inside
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

## The two passes

<a id="11_bounds/4_intersection::lem::trivial"></a>`lem::trivial` << [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request)

**Lemma (Linear dependence on logarithmic order).**
Fix the ordinary algorithm and the string bound as above. Let $G$ be a quotient of a permutation group on $a$ points, with $G\in\widehat\Gamma_d$, and put $\ell=\lceil\log |G|\rceil$. At input size $N$, internal intersection in $G$ reduces to $(d+a+2)^{O(1)}$ faithful requests, each of degree at most
$$
                 (1+\ell)\mathfrak s(d,N)^{O(1)}.
$$
The local work is at most $2^{O(\mathsf F(d))}N^{O(1)}$. The reply includes the full preimage in the original cover.

**Proof.**

1. **Recompress first.** A cover of degree zero or one is trivial. Otherwise use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) on the ambient group, the denominator and both lifted operand subgroups. Keep the representatives and the original return maps. In this calculation the new size $N_0$ is polynomial in $d+a+2$, even if $N$ is much larger. We have $\ell\le a^2$ and $\mathfrak s(d,N_0)\le\mathfrak s(d,N)^{O(1)}$. Apply [small](3_small.md#11_bounds/3_small::thm::small). The number of questions is polynomial in $d+a+2$, and each faithful degree $v_0$ satisfies
   $$
                  v_0\le (1+\ell)^2\mathfrak s(d,N_0)^{O(1)}.
   $$

2. **Two finite substitutions.** If $v_0\le d$, retain the question as it stands. Otherwise substitute [preparation](#11_bounds/4_intersection::lem::preparation) once. For each resulting question of degree $v_1>d$, substitute it once more. Retain every smaller question without further expansion. These two substitutions invoke only the preceding reductions. In particular they have no access to a solver for the present lemma.

   Write $\sigma_0=\mathfrak s(d,N_0)$. The first degree is at most a fixed power of $N_0$, as are the later ones by induction. Thus every factor $(d+2)^C(1+\log(v_i+2))^C$ in a substitution is at most $\sigma_0^{O(1)}$. On a branch with both substitutions we obtain
   $$
       v_2\le v_1^{2/3}\sigma_0^{O(1)}
           \le v_0^{4/9}\sigma_0^{O(1)}
           \le(1+\ell)^{8/9}\sigma_0^{O(1)}
           \le(1+\ell)\sigma_0^{O(1)} .
   $$
   An earlier stop costs at most $d$ points. No decrease of the intermediate degrees is needed for these two substitutions.

3. **Trace and lift.** Each substitution starts with a compressed faithful input and has at most $(v_i+2)^{O(1)}$ occurrences. The product of a fixed number of these polynomial bounds is polynomial in $d+a+2$. Restore a representative and the entire source subgroup at each return before continuing on the actual reply. All copies of a kernel and all saved maps belong to the caller. By [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) the sum of the local costs, including lifting to the original cover, has the stated bound. $\blacksquare$

---

<a id="11_bounds/4_intersection::prop::pass"></a>`prop::pass` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request), [11_bounds/1_local::def::local](1_local.md#11_bounds/1_local::def::local), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Proposition (The square-root pass).**
For $s>d$ put $L=1+\lceil\log(s+2)\rceil$. From a faithful request of degree $s$ one obtains at most $(s+2)^{O(1)}$ internal intersection requests in $\widehat\Gamma_d$. Each has a cover of degree $a$, length $N'$ and quotient of logarithmic order $\ell$ satisfying
$$
 \begin{aligned}
     d+2+a&\le(s+2)^{O(1)}, &
     N'&\le(\mathfrak q_d(s+2))^{O(1)},\\
     (1+\ell)^2&\le s\big((d+2)^A L^B\big)^2
 \end{aligned}
$$
for absolute integers $A,B$. All four generator lists are compressed to length at most $a^2$. The local cost is $2^{O(\mathsf F(d))}(s+2)^{O(1)}$.

**Proof.**

1. **Fix the partition.** Use [cut](#11_bounds/4_intersection::lem::cut) with exponent $1/2$ and [localization](1_local.md#11_bounds/1_local::prop::localization) with this partition. Only the paired subgroup, the denominator and the current comparisons change during the searches. The block image $P$ and the local groups $L_\alpha$ satisfy
   $$
          \log|P|\le14\eta_d\sqrt{s}(1+\log s)\log(s+2),\qquad
          \log|L_\alpha|\le\sqrt{s}\log(s+2).
   $$
   Every short question uses a section over a subgroup of $P\times B_0$ with $B_0$ one of the groups in [local](1_local.md#11_bounds/1_local::def::local). Its auxiliary group $Z$ acts faithfully on $(d+2)^{O(1)}L^{O(1)}$ points by [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates).

2. **Use a single joint group.** Take the full inverse images of both operands in the defining subgroup of $(P\times B_0\times Z)\wr W$. Use their actual generators and representatives to generate a common ambient subgroup. Retain the same outer permutation in both projections and keep all relations between the coordinates. We may use this subgroup with trivial denominator, since equality in the section is tested by intersection of the two full inverse images. Equivalently one may retain the given denominator inside the subgroup. In either case [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) applies, using the supplied $W\in\widehat\Gamma_d$ even when $q>d$.

   Put $m=\deg B_0+\deg Z$ on disjoint domains. For $L_\alpha^2$ use two copies of $\alpha$. For $B_D$ use $r\le2\log |L_\alpha|$ and the domain of degree at most $3rd\log d$. Hence $m\le\sqrt{s}(d+2)^{O(1)}L^{O(1)}$. Represent $P$ on the at most $s$ blocks. With one extra marker per position the cover degree is at most $q(s+m+1)$, polynomial in $s+2$. Recompress the four lists by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift), discarding each redundant generator, including identities. A strictly growing chain obtained while adjoining generators has at most $\log(a!)\le a^2$ steps. Save the maps for recovering the original section.

3. **Price the quotient.** Since $d<s$, we have $\log(m+2)=O(L)$. The disjoint action gives $\log|B_0\times Z|\le m\log(m+2)$. The quotient order is at most that of the displayed wreath product. In particular
   $$
       1+\ell\le 2+q\big(\log|P|+m\log(m+2)+q\big)
               \le\sqrt{s}(d+2)^A L^B
   $$
   after increasing the fixed exponents. Here $q\le(d+2)^{O(1)}$. Preparing and reading each record takes polynomial time in $\mathfrak q_d(s+2)$ and lifting uses [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). The number of occurrences is the count of [localization](1_local.md#11_bounds/1_local::prop::localization), with each occurrence converted once. This proves all the bounds. $\blacksquare$

---

<a id="11_bounds/4_intersection::lem::candidates"></a>`lem::candidates` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request)

**Lemma (Candidate degrees).**
With the same hypotheses, at degree $s>d$ there are at most $(s+2)^{O(1)}$ faithful requests, each of degree $v$ satisfying
$$
                 v^2\le s\big((d+2)^C(1+\log(s+2))^C\big)^2
$$
for one absolute $C$. The remaining cost is $2^{O(\mathsf F(d))}(s+2)^{O(1)}$.

**Proof.**

Apply [trivial](#11_bounds/4_intersection::lem::trivial) to each actual question of [pass](#11_bounds/4_intersection::prop::pass). The cover degree bounds the count of its children by a fixed power of $s+2$. Only the logarithm of $N'$ occurs in their degree estimate. Indeed $1+\log N'=O(1+r_d^2+\log(s+2))$, so $\mathfrak s(d,N')$ is polynomial in $d+2$ and $1+\log(s+2)$. Multiplying the linear estimate in $1+\ell$ by this polynomial and squaring gives the claim. Sum the local costs and the numbers of occurrences by [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution). The parent lifts each answer, including the kernel, before resuming its calculation. $\blacksquare$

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
                     \tfrac{1}{4}\log s
                       \le C r_d+C\log(1+x).
   $$
   For $s\ge2$ we have $x\le1+\log s$. By [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb), $C\log(1+x)\le x/8+C'$ with an absolute $C'$. Hence $(x-1)/4\le Cr_d+x/8+C'$ and $x=O(r_d)$. The degree bound of [candidates](#11_bounds/4_intersection::lem::candidates) now gives $\log(v+2)=O(r_d)$. Apply [binary](../2_groups/1_presentations.md#2_groups/1_presentations::lem::binary) on the diagonal with [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Even on $v^2$ points the exponent is $O(r_d^\nu)=O(\mathsf F(d))$. Thus all rejected candidates are paid for at their parent, using the polynomial count of [candidates](#11_bounds/4_intersection::lem::candidates).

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
