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

A cut can leave as many terminal blocks as points. We group the leaves below each root by their immediate parents. Each such parent contains more than $\sqrt{s}$ points, and the action on its children is primitive. We use the partition of the original points first, then the partition of the block labels by their parents.

## Choosing the blocks

<a id="11_bounds/4_intersection::lem::cut"></a>`lem::cut` << [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Lemma (Terminal blocks and their parents).**
Let $H\le S_s$ belong to $\widehat\Gamma_d$ with $s\ge2$ and put $x=\log(s+2)$. In polynomial time on the permutation data one can construct an $H$-invariant forest with the orbits as roots. Its leaves form a partition $\mathcal B$. Let $\mathcal P$ be the set of immediate parents of leaves below the roots. Write $P,L_\alpha$ as in [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover).

1. **Points.** Each $\alpha\in\mathcal B$ has $|\alpha|\le\sqrt{s}$ and $\log|L_\alpha|\le\sqrt{s}\,x$.
2. **Block labels.** Delete the labels of whole orbits in $\mathcal B$. On the remaining labels $P$ acts faithfully and preserves the partition into the child sets $C_\beta$ for $\beta\in\mathcal P$. We have
   $$
      |\mathcal P|\le\sqrt{s},\qquad
      \log|R_\beta|\le14\eta_d x ,
   $$
   where $R_\beta$ is the group induced on $C_\beta$ by its setwise stabilizer in $P$.

**Proof.**

1. **Points.** Start with the orbits. Keep a block $\alpha$ as soon as $|\alpha|^2\le s$. On a larger block its setwise stabilizer is transitive, since an element carrying one point of the block to another must preserve the block. The distinct translates of this block are disjoint and number at most $s$. Compute its stabilizer as a point stabilizer on that orbit of blocks.

   Use [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks) to subdivide it with primitive action on the children. Transport the subdivision to its translates. Invariance under the stabilizer makes it independent of the transporter. Each child has at most half as many points as its parent. The forest has at most $s$ leaves and fewer than $s$ internal vertices, so the construction takes polynomial time. At a leaf use $|L_\alpha|\le|\alpha|!$.

2. **Block labels.** The children of each parent have equal size by transitivity. If one child is a leaf, all are leaves. No member of $\mathcal P$ can therefore contain another, even at different depths. Overlapping nodes in a tree are nested, so these parents are disjoint. Each contains more than $\sqrt{s}$ points, proving the count.

   Each deleted label is fixed by $H$. The remaining labels form the disjoint union of the sets $C_\beta$ of children of $\beta\in\mathcal P$. The forest is $H$-invariant, and the preimage of the stabilizer of $C_\beta$ is exactly $H_\beta$ since the children have union $\beta$. Its action there is primitive and is a section of $H$. Apply [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section), [parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters) and [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive). If no orbit splits then $P=1$ on the empty set of remaining labels. $\blacksquare$

---

## Localizing a second time

<a id="11_bounds/4_intersection::lem::candidates"></a>`lem::candidates` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request), [11_bounds/1_local::def::local](1_local.md#11_bounds/1_local::def::local), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (Candidate degrees).**
Fix the ordinary implementation and corresponding string bound of [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). For $s>d$ each faithful request of degree $s$ reduces to at most $(s+2)^{O(1)}$ faithful requests, each of degree
$$
                    v\le \sqrt{s}\,(d+2)^C(1+\log(s+2))^C
$$
for an absolute constant $C$. The local work is $2^{O(\mathsf F(d))}(s+2)^{O(1)}$.

**Proof.**

1. **Keep the coordinates together.** Apply [localization](1_local.md#11_bounds/1_local::prop::localization) with the partition $\mathcal B$ of [cut](#11_bounds/4_intersection::lem::cut). Since $d<s$ and the input lists are compressed, take $N=(s+2)^{O(1)}$ and write $\sigma=\mathfrak s(d,N)$. For one short request take full inverse images of both operands in the subgroup defining the section, by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). We can intersect the lifted cosets in the ambient group
   $$
                       G=(P\times B\times Z)\wr W,
                       \qquad W\le S_q .
   $$
   They stay in their defining subgroup. Keep its maps for the return. By [local](1_local.md#11_bounds/1_local::def::local) and [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), $G\in\widehat\Gamma_d$, $q\le(d+2)^{O(1)}$ and $Z$ has a short faithful domain.

   Let $m=\deg B+\deg Z$ on disjoint faithful domains. For $B=L_\alpha^2$ use two copies of $\alpha$. For $B_D$ use $r\le2\log|L_\alpha|$ and degree at most $3rd\log d$. Thus $m\le\sqrt{s}\,\sigma^{O(1)}$. Use $q$ copies of the retained block labels and these $m$ points, adding one marker per copy for $W$. This realizes $G$ faithfully even when no label remains. Its degree $t$ satisfies
   $$
                         t\le q(s+m+1)=(s+2)^{O(1)}.
   $$

2. **Partition the new domain.** In each copy group the block labels by $C_\beta$. Leave each of the other $m+1$ points in a singleton. This gives a $G$-invariant partition $\mathcal C$, since $P$ permutes the child sets and $W$ moves whole copies. Singletons can be permuted. Write $Q$ for the action on $\mathcal C$ and $L'_\gamma$ for the action of $G_\gamma$ on $\gamma\in\mathcal C$. Then
   $$
        b=|\mathcal C|=q(|\mathcal P|+m+1)\le\sqrt{s}\,\sigma^{O(1)},
        \qquad \log |L'_\gamma|\le14\eta_d\log(s+2).
   $$
   Indeed a singleton has trivial internal action. Stabilizing a copy of $C_\beta$ forces its position to be fixed, and the action there lies in $R_\beta$. This partition uses the original forest even if the first calculation has restricted the cosets.

3. **Solve the local projection.** Apply [localization](1_local.md#11_bounds/1_local::prop::localization) to the intersection in $G$ with $\mathcal C$. Each new short request is in a section of
   $$
                 (Q\times B'\times Z')\wr W',\qquad W'\le S_{q'}.
   $$
   By [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates), the second localization and its projection tests admit a common input bound $N_*\ge N$ polynomial in $\mathfrak q_d,N$. Consequently
   $$
        \sigma\le\mathfrak s(d,N_*)\le\sigma^{O(1)} .
   $$
   Use [local](1_local.md#11_bounds/1_local::def::local) again. If $B'=(L'_\gamma)^2$, its log order is at most $28\eta_d\log(s+2)$ even when $\gamma$ is large. For $B'_D$ the bound $r\le2\log|L'_\gamma|$ gives a short faithful domain. The trivial case and $Z'$ have short domains as well. On a domain of degree $u$ the log order is at most $u\log(u+2)$. Thus with $J=(B'\times Z')\wr W'$,
   $$
                \log|J|\le q'\bigl(\log|B'|+\log|Z'|+\log(q'+1)\bigr)
                         \le \sigma^{O(1)} .
   $$
   Here $q'\le(d+2)^{O(1)}$ and $\eta_d\le(d+2)^2$. Take full inverse images in the subgroup defining this second section. Use [paired](../2_groups/3_services.md#2_groups/3_services::lem::paired) with $B'\times Z'$ first. Since $\lceil\log|J|\rceil\le\mathfrak s(d,N_*)^{O(1)}$, [small](3_small.md#11_bounds/3_small::thm::small) solves the intersection in $J$ locally, without a recursive call.

4. **Keep the paired coset.** If the intersection is empty, this request fails. Otherwise [agreement](../2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement) gives all pairs of lifts agreeing in $J$. Project that coset to $(Q\wr W')^2$ and test the diagonal by part 2 of [actions](2_linear.md#11_bounds/2_linear::lem::actions). The action of $Q$ is faithful on the $b$ parts by definition. Two disjoint copies with one marker per position in each give one faithful request of degree
   $$
                         v=2q'(b+1)\le\sqrt{s}\,\sigma^{O(1)} .
   $$
   Both projections use the same outer permutation. Together they are injective on the ambient wreath product. Pull the diagonal answer back inside the paired coset, retaining the whole kernel on its subgroup. The survivors are precisely the equal pairs. Project to either entry and return to the section. Use the supplied $W,W'$ throughout, including when their degrees exceed $d$.

5. **Count occurrences.** The two applications of [localization](1_local.md#11_bounds/1_local::prop::localization) give at most $(d+s+2)^{O(1)}$ requests and at most $(d+t+2)^{O(1)}$ per first request. Each second request supplies at most one proposal. Multiplying the two counts gives a polynomial in $s+2$ even when $N_*$ contains powers of $\mathfrak q_d$. Compress each proposal on its own points. The caller restores the answers through both reductions, including all kernels, before proceeding to the next comparison. The fixed number of substitutions gives the claimed cost by [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). $\blacksquare$

---

<a id="11_bounds/4_intersection::cor::linear_order"></a>`cor::linear_order` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request)

**Corollary (Linear dependence on logarithmic order).**
With the same algorithms let $G\in\widehat\Gamma_d$ have a permutation cover of degree $a$ and put $\ell=\lceil\log|G|\rceil$. On input of size $N$, internal intersection in $G$ reduces to $(d+a+2)^{O(1)}$ faithful requests of degrees at most
$$
                         (1+\ell)\mathfrak s(d,N)^{O(1)}
$$
with local cost $2^{O(\mathsf F(d))}N^{O(1)}$.

**Proof.**
Use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to compress the permutation lists of the cover, denominator and both lifted subgroups, retaining the representatives and the return maps. The compressed length $N_0$ is polynomial in $d+a+2$, so $\mathfrak s(d,N_0)\le\mathfrak s(d,N)^{O(1)}$. Apply [small](3_small.md#11_bounds/3_small::thm::small). Since $\ell\le a^2$, both the number of requests and each degree $v_0$ are polynomial in $d+a+2$. Writing $\sigma=\mathfrak s(d,N)$ gives $v_0\le(1+\ell)^2\sigma^{O(1)}$.

Keep a request of degree at most $d$. On every larger one substitute [candidates](#11_bounds/4_intersection::lem::candidates) exactly once. The bound $1+\log(v_0+2)\le\sigma^{O(1)}$ gives
$$
                  v\le\sqrt{v_0}\,\sigma^{O(1)}
                    \le(1+\ell)\sigma^{O(1)}.
$$
The counts multiply to a polynomial in $d+a+2$. Lift each full answer before continuing. Apply [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) to the local work. The calculation of [candidates](#11_bounds/4_intersection::lem::candidates) itself used only the short log order case of [small](3_small.md#11_bounds/3_small::thm::small). $\blacksquare$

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

2. **Price of a rejected child.** Write $x=\log(s+2)$. Put $M=(d+2)^C(1+x)^C$ as in [candidates](#11_bounds/4_intersection::lem::candidates). A rejected child satisfies $s^3<v^4\le s^2 M^4$. Hence $s<M^4$ and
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
For a quotient $G$ use [linear_order](#11_bounds/4_intersection::cor::linear_order) with $\log|G|\le N^2$ by the cover degree. The new faithful degrees are polynomial in $d+2,N$ and the number of calls is polynomial in $N$. Use [faithful](#11_bounds/4_intersection::thm::faithful) on each. Retain all the original maps and denominators for returning the full answer.

For a table apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) once. Each request lifts to the full short group by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). If $D=\ker\pi$ and $Y$ acts on $a$ points, the componentwise quotient gives
$$
        (G\times Z)\wr W \simeq
        \bigl((Y\times Z)\wr W\bigr)/(D\times 1)^q .
$$
The permutation cover uses $q(a+\deg Z+1)$ points. Apply the class assumption to the quotient. Its base and the supplied top $W$ belong to $\widehat\Gamma_d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) and [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), even when $q>d$.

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
