---
namespace: 11_bounds/1_local
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../4_tables/4_match.md
  - ../7_vectors/5_entries.md
  - ../7_vectors/6_affine.md
  - ../8_restriction/1_tables.md
  - ../9_structure/1_factors.md
  - ../9_structure/2_links.md
  - ../10_abelian/1_projections.md
---

# Localizing intersection on one partition

Fix an implementation of ordinary transport<sup>[oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle)</sup>, with its corresponding string bound<sup>[sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)</sup>. We first identify the groups on which an intersection is needed. No balance between the number of blocks and their sizes is assumed in this step.

<a id="11_bounds/1_local::def::local"></a>`def::local` << [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/5_compact::def::compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact)

**Definition (Local groups).**
For a partition $\mathcal B$ of the faithful action of $H\le S_s$ as in [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), use $P$ for the block image and $L_\alpha$ for the full action of $H_\alpha$ on $\alpha$. Allow the following groups $B$ with the indicated faithful domains.

| Group $B$ | Degree available |
|---|---|
| $1$ | $1$ |
| $L_\alpha^2$ | $2\lvert\alpha\rvert$ on disjoint copies |
| $B_D$ from [joint](../9_structure/1_factors.md#9_structure/1_factors::lem::joint) at any reached quotient | At most $3rd\log d$ where $r\le 2\log \lvert L_\alpha\rvert$ for some original $\alpha$ |

Each request is over a subgroup of $P\times B$. All groups $P,L_\alpha^2,B_D$ and their displayed products belong to $\widehat\Gamma_d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) and [joint](../9_structure/1_factors.md#9_structure/1_factors::lem::joint). In particular the conjugation image need not be a subgroup of the original block group giving its numerical bound. A direct intersection in either component counts as a short request with one position, trivial outer group and trivial extra coordinate.

---

<a id="11_bounds/1_local::prop::localization"></a>`prop::localization` << [def::local](#11_bounds/1_local::def::local), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle)

**Proposition (One partition for the whole calculation).**
Given an invariant partition of a faithful $H\le S_s$ in $\widehat\Gamma_d$, internal intersection reduces to short requests over groups $P\times B$ of [local](#11_bounds/1_local::def::local). At input size $N$ the costs are
$$
 \begin{aligned}
    \text{local work}&\le 2^{O(\mathsf F(d))}N^{O(1)},\\
    \text{number of requests}&\le(d+s+2)^{O(1)},\\
    \text{bits per request}&\le(\mathfrak q_d N)^{O(1)}.
 \end{aligned}
$$
The constants are uniform over partitions and over all restrictions in this calculation.

**Proof.**

1. **The outer calculation.** Degree zero or one is trivial. For $s\ge2$ use [pair](../8_restriction/1_tables.md#8_restriction/1_tables::lem::pair) with one intersection in $P$. At each search build the four original tables by at most $4s^2$ intersections in local squares. Keep the joint subgroup, including any correlation accumulated in earlier searches. By [restart](../8_restriction/1_tables.md#8_restriction/1_tables::prop::restart) there are at most $1+2\log|H|$ searches. They all use the same original partition. After every restart initialize $R=1$ and recompute $P_0,K_0,F_\alpha$ for the new paired subgroup.

2. **One search.** We prove the restriction assertion for any four tables on the current quotient, with row action through $P_0$. Test the identity and generators by [symbols](../8_restriction/1_tables.md#8_restriction/1_tables::lem::symbols). Return on fullness. If $K=1$, then $G\simeq P_0\le P$, so solve the cross table by [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) and return. Otherwise compute the radical of $K$ by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Use [nonabelian](../9_structure/2_links.md#9_structure/2_links::prop::nonabelian) when it is trivial and [abelian](../10_abelian/1_projections.md#10_abelian/1_projections::prop::abelian) otherwise.

   Both steps either finish or choose a single nontrivial $G$-normal subgroup $S\le K$ and one necessary comparison on $G/S$ with a known failure. Specifically, with $\pi:G\to G/S$ and child tables $A'$ we have
   $$
                    \pi(\mathcal T^{xy}(A))\subseteq
                       \mathcal T^{xy}(A')\subsetneq G/S.
   $$
   The first inclusion suffices. For projected tables on $I$ or $\mathcal D$ the rows are fixed by $K$. The affine tables on original blocks have the same property. Thus the child has the required row action.

   Replace $R$ by the inverse image of $S$ in $\widetilde G$. This increases the denominator and preserves $P_0$, $K_0$ and the original $F_\alpha$. On return just pull back the restriction by [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Induction on $|K|$ proves correctness. There are at most $1+\log|K_0|$ visited groups in this search, since the return never initiates another quotient call.

3. **Row and dimension bounds.** Write $c=2s\lceil\log(s+2)\rceil$. Every subgroup or quotient of the paired group has log order at most $c$. Persistent row sets are the original blocks or a collection of minimal normal subgroups from a visited kernel. Each such collection has size at most $c$ by the direct product in [layer](../9_structure/1_factors.md#9_structure/1_factors::def::layer). Projecting a table keeps its row set. Hence $|I|\le c$ throughout.

   In a nonabelian step there are at most $4c^2$ entries each for individual factors and for roots. By [individual_tables](../9_structure/1_factors.md#9_structure/1_factors::lem::individual_tables) an individual entry uses one table on the old rows. By [root_tables](../9_structure/2_links.md#9_structure/2_links::lem::root_tables) a root entry uses at most $c+1$ tables on ordered pairs. There are at most $c^3+c$ edges including loops and at most $3cd\log d$ points per edge before taking the ordered pairs. These tables act through the subgroup of $P_0\times B_D$ described in [joint](../9_structure/1_factors.md#9_structure/1_factors::lem::joint).

   An elementary abelian step has at most $1+4s^2$ affine calls in dimension at most $c^2$. Each linear part has the source on at most $2sc$ points from [moving](../10_abelian/1_projections.md#10_abelian/1_projections::lem::moving). Calls use $P_0$ or the joint image in $P_0\times L_\alpha^2$. Hence [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) and [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) give only $(d+s+2)^{O(1)}$ short requests per visited group. A request over $J\le P\times B$ is also one over $P\times B$, since $(J\times Z)\wr W$ embeds in $((P\times B)\times Z)\wr W$ by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath).

4. **Records and total cost.** Store each persistent coset on the original pair of degree-$s$ domains. Use full preimages for denominators, at most $(2s+1)^2$ generators per subgroup, one representative per nonempty entry and explicit permutations on the current row set. These data have length polynomial in $s+2$ by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). New tables replace old ones. Even preserving the quotient maps for all returns costs polynomial space in $s+2$.

   Recompute local actions on the current generators by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). Simple group identifications may take $(\mathfrak q_d N)^{O(1)}$ work, but only the compact actions enter the position counts. All paths, roots, individual lifts on quotient generators and propagated kernel generators used outside the table and affine algorithms have polynomial counts in $d+s+2$. Return each computed coset to its original cover and compress it before another round as in [presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation). Thus only a fixed number of nested increases in record length occurs, even along a long chain of quotients.

   Apply [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) and [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) to the table and affine algorithms. Sum over the two chains of part 1 and part 2, visiting at most $(c+1)^2$ groups in total. Neither the list sizes allowed in local computations nor the bit lengths of replies multiply the number of continuing requests. This gives all three estimates. $\blacksquare$
