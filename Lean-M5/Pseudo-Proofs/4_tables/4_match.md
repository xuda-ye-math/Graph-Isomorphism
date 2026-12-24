---
namespace: 4_tables/4_match
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - 1_labels.md
  - 2_wreath.md
  - 3_chains.md
---

# Matching an explicit table with polynomially many questions

Only the number of rows and the degree parameter should govern the number of questions. A multiplication table for a simple group, even when affordable as local data, may have far more entries. We first handle the merge in which this distinction matters.

<a id="4_tables/4_match::lem::one_factor"></a>`lem::one_factor` << [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (One transitive simple image).**
Suppose a compatible table on $\ell>1$ rows is given in a section $K$ of $H\in\widehat\Gamma_d$. Suppose the row image $Y$ contains a given transitive normal nonabelian simple group $T$, outside the natural alternating family $A_j$ for $j\ge7$. Then the full match can be computed with $(d+\ell+2)^{O(1)}$ short requests over $H$. Local work and each request length are $(\mathfrak q_d N)^{O(1)}$.

**Proof.**

1. **Removing the outer action.** By [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters) and [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) one can list $T$. Its least proper subgroup index is at most $d$ since a moved point in an embedding in $S_d$ has a proper stabilizer. Conjugation maps $Y$ into $\operatorname{Aut}(T)$ with image containing the inner group. Its kernel centralizes the transitive $T$ and hence acts freely, since a fixed point forces all points fixed. Thus by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action)
   $$
                       [Y:T]\le3\ell\log\mu(T).
   $$
   Traverse these cosets, lifting to $K$ and taking full preimages. Move each target back by its representative by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Restrict every entry to the preimage of $T$ by an ordinary intersection, a short request with one row. The whole row kernel is present. The separate answers can be merged because together they are exactly the match coset of [solution_coset](../2_groups/1_presentations.md#2_groups/1_presentations::lem::solution_coset).

2. **The leaves.** In the remaining group the row image is $T$. Identify the rows with the cosets of a point stabilizer $V$. Construct the tree of [chain](3_chains.md#4_tables/3_chains::thm::chain) with leaf stabilizer $B$ and projection $\pi:Bg\mapsto Vg$. For leaves $a,b$ intersect the entry for $(\pi(a),\pi(b))$ with the actual transporter from $a$ to $b$. This requires at most one ordinary intersection. Both conditions compose around an inverse, so the new table is compatible. For a single element satisfying the original table the required leaf arrows are its own action on the leaves. Conversely a match at all leaves satisfies every row by surjectivity.

3. **From the leaves to the root.** Compute an entry for every pair of nodes at the same level. Its elements send the first to the second and satisfy the constraints on every leaf below the first. Align a reachable pair by one transporter and use its source stabilizer on the children. Translate and restrict the already computed child entries by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). They are compatible since the same three arrows carry every descendant leaf.

   The actual row image $W$ on this star is an image of a subgroup of $T$. List it locally and use [one](../2_groups/3_services.md#2_groups/3_services::lem::one) with this $W$. There is one short wreath intersection besides the ordinary alignment intersections. Indeed $W\in\widehat\Gamma_d$ and the number of children is $\mu(T)^{O(1)}$. Return the answer on the parent group, retaining all kernels and restoring the representative.

   The tree has at most $2\ell^C$ nodes for an absolute $C$. Every node pair is computed just once, using at most polynomially many children and child pairs. The lists of the star images have length bounded by a polynomial in $|T|$ and the row data. The diagonal intersection is made only after assembling the independent changes, never once per element of $W$. No wreath product is retained for the next level. This proves both bounds. $\blacksquare$

---

<a id="4_tables/4_match::lem::listed"></a>`lem::listed` << [4_tables/2_wreath::def::columns](2_wreath.md#4_tables/2_wreath::def::columns), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (Permuted listed factors).**
In a nonabelian merge of [columns](2_wreath.md#4_tables/2_wreath::def::columns) with $t$ children, suppose $T$ is outside the natural alternating case. With acting group a section of $H\in\widehat\Gamma_d$, the child entries can be merged with $(d+t+2)^{O(1)}$ short requests over $H$ and $(\mathfrak q_d N)^{O(1)}$ local work and bits per request.

**Proof.**

1. **Orbit families.** One child needs no merge. Otherwise the image of $D$ on the children is a transitive product $F=T^k$, after dropping the simple factors acting trivially. Indeed $D'$ acts trivially and normal subgroups of a simple product are subproducts by [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals). The parent stabilizer permutes the retained factor names. By [transitive_product](../2_groups/2_sections.md#2_groups/2_sections::lem::transitive_product), $2^k\le t$.

   For $I\subseteq\{1,\ldots,k\}$ write $F_I$ for its subproduct. Make a node $(I,O)$ for each orbit $O$ of $F_I$. Its descendants immediately below it, tagged $i\in I$, are all $(I\setminus\{i\},O')$ with $O'\subseteq O$. The nodes are permuted by the parent stabilizer. There are at most $2^kt\le t^2$ nodes. At the bottom the given constraints are on individual children. At the top the single node covers the whole child set.

2. **Meaning of an entry.** For every pair at the same level store all elements carrying one node to the other that satisfy all row conditions on its set $O$. By [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) the entries are cosets or empty and form compatible tables. To compute an entry align the two nodes and work in the source node stabilizer $G$. For each $i,j\in I$ impose $i^g=j$ and all the constraints between the descendants tagged $i$ and those tagged $j$. We explain the computation next.

   For a fixed $i$ the descendants tagged $i$ partition $O$. The new entry is therefore exactly the conjunction of the arrow $i\mapsto j$ and the full conditions on $O$ after alignment. This implies ternary compatibility even when different tagged families share descendants. Match the tag table by subset pairs.

   On equal-size subsets prescribe a target for the first remaining source tag, intersect its entry with the stored answer for the two remainders and combine the successful pieces by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). For the empty subsets use $G$. There are at most $4^k$ subset pairs and at most $k$ choices per pair. One common element must meet all the constraints.

3. **One tag arrow.** Align a reachable arrow $i\mapsto j$ by an element of $G$, then use the tag stabilizer $G_i$. Its rows are the $F_{I\setminus\{i\}}$-orbits in $O$. The lifts in $D$ of the pure $i$-th factor preserve $O$ and fix factor names.

   Their row image is transitive since $F_I$ is transitive on $O$ and the remaining factors of $F_I$ fix the rows. It is normal in the row image of $G_i$, which normalizes the $i$-th factor. If there is more than one row this image is a copy of $T$ by simplicity. Apply [one_factor](#4_tables/4_match::lem::one_factor) to the translated descendant entries. With a single row just restrict that entry. Restore both alignments at their respective returns.

   The constructions use actions on the original rows and factor names by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Traverse the nodes in increasing order of $|I|$ and store one compressed answer per pair, so the number of levels is never an exponent in the count. Since $4^k\le t^2$, all ordinary restrictions, one-factor computations and subset intersections together satisfy the bounds. $\blacksquare$

---

## Assembly over the block tree

<a id="4_tables/4_match::thm::tables"></a>`thm::tables` << [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [4_tables/2_wreath::def::columns](2_wreath.md#4_tables/2_wreath::def::columns)

**Theorem (Short requests for explicit actions).**
Given a compatible table on $m$ rows in an explicit action of $H\in\widehat\Gamma_d$ or of a section of $H$, the full match can be computed with
$$
       (d+m+2)^{O(1)}\quad\text{short requests over }H
$$
and $(\mathfrak q_d N)^{O(1)}$ local work and bits per request. In particular the size of a listed group need not enter the number of requests.

**Proof.**

1. **Arbitrary actions.** In each orbit construct a tree of blocks. At a nonsingleton block take a maximal proper block system under its setwise stabilizer by [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks). The stabilizer acts transitively there, since every transporter between its points must preserve that block. Transport the chosen subdivision to all translates. This is well defined by its invariance under the stabilizer.

   Compute complete answers between pairs of blocks bottom up. Use the aligned child entries and [fixed](2_wreath.md#4_tables/2_wreath::lem::fixed) for the primitive image of the block stabilizer, with the entire chief series of the primitive image and its last index $j=s$. The chief series is obtained by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). The entries have already been computed, so their costs add. Intersect the results over the original orbits. The empty domain imposes no restriction.

2. **Series.** Each primitive image of degree $b$ has total nonabelian multiplicity at most $3\log b$ and abelian order product at most $b^4$ by [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive). For a pair of blocks the first visit of [fixed](2_wreath.md#4_tables/2_wreath::lem::fixed) has $b$ rows, hence the count there is at most $b^{18}$. A subsidiary visit has at most $b^4$ rows.

   The series length is at most $\log(b!)$, and all loops over abelian layer elements, row pairs and pivot images at one visit have polynomial length in $b$. The block trees have fewer than twice as many nodes as original points. Each internal intersection in the preliminary alignments is a short request with $q=1$ and trivial $Z$. Work on a section by taking full preimages.

   Thus the number of merges is polynomial in $m+2$ with $a=O(\log(m+2))$ factors and $t\le\max(m,m^4)$ children. For a listed simple factor outside the natural alternating branch use [listed](#4_tables/4_match::lem::listed), which already has the required count. In the remaining steps assume $T=A_v$ with $7\le v\le d$.

3. **Image.** Use [columns](2_wreath.md#4_tables/2_wreath::def::columns). The pairs act in the stated right order, inducing on children the permutation of $h$ because $l$ fixes $C_0$. The stabilizer $S$ is generated by the $L$ conjugations and the right translations by $M$. Thus the labels are distinct exactly on distinct children. Find representatives by orbit search with lifts in $D$. Pull each child entry back through the first projection, which is onto $H_B$.

   In particular, with $\tau_x$ a right translation, $S\tau_x=S\tau_y$ if and only if $\tau_x\tau_y^{-1}\in S$, or $xy^{-1}\in M$. This is precisely $Mx=My$. The first projection is onto since $H_B=LD$. To impose a child entry in the joint image, lift its generators and representative through this projection and include the projection kernel. Discarding that kernel could exclude some admissible label movements.

   Keep the joint image in $H_B\times Z$ and use the second projection to move labels. Here $Z$ is an image of a subgroup of the product of two sections of $H$. It is in $\widehat\Gamma_d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Each coordinate of a translation can be recovered from its conjugation on that simple factor since the factor is centerless. Obtain the actions by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic).

   For the faithful domain of $Z$ use [translated](../2_groups/5_compact.md#2_groups/5_compact::lem::translated). With the same model in every coordinate its degree is
   $$
             2a|Y(T)|\le 6a d\log d\le\mathfrak{s}(d,N)^{O(1)}
   $$
   by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action) and $a=O(\log N)$. Store the permutations of both the compact points and the local labels for the same generators. Faithfulness makes the second list a well-defined action of the first image. Membership programs and full preimages recover the actual lifts. All subsequent restrictions keep these two actions of the same subgroup. The auxiliary group is the actual image, so the full outer automorphism group need not belong to $\widehat\Gamma_d$.

4. **Natural letters.** In the alternating case the graph of $z_i$ is transported by

   $$
   (b,b^{z_i})\longmapsto (b^{\tau_i},b^{z_i\tau_i f_j}).
   $$

   This gives precisely the prescribed coordinate map. The identity tuple and single-coordinate inputs again determine the translation, factor permutation and automorphisms. The conjugators on letters are unique by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). Thus the columns give a faithful action and the sign clusters respect multiplication.

   Use [active](2_wreath.md#4_tables/2_wreath::lem::active) with empty common set in [split](1_labels.md#4_tables/1_labels::lem::split). The ordinary columns and the sign clusters are two separate systems. An active orbit of the current subgroup meets clusters in only one of these systems, always in the same number of points per cluster. If it meets $s$ clusters in $w$ points each, use weight $3(s-1)+3w$ from [natural](1_labels.md#4_tables/1_labels::lem::natural).

   For $s>1$ split its clusters in half and otherwise split the active points in half when $w>1$. The log index is at most $s$ or $w$, respectively, and is paid by the drop in the weight. The initial maximum weight is $O(a+1+\log t)$ by the active set bound. Descendant row expansion and node counts are therefore $2^{O(a)}(t+1)^{O(1)}$ times polynomial factors. The setwise stabilizers and split transversals can be found by subset orbit enumeration within this allowance. The proof uses only the current active points. No previously omitted letters are reinstated in a split.

5. **Terminal.** With one active point the images of that point distinguish the labels on either side by the common restriction property. Add dummy rows on all other points as in [terminal](1_labels.md#4_tables/1_labels::lem::terminal). For a proposed pair of clusters take a genuine transporter between them and align the target, rejecting unreachable pairs. Work in the stabilizer of the source cluster.

   This terminal is the one place where using the full cluster size in the natural subset algorithm could introduce an unwanted factor. Instead, for a source cluster $C$ and target $C'$ choose $z$ with $C^z=C'$. For $b,b'\in C$ use the entry $T_{b,(b')^z}$ intersected with $H_Cz$ in the current label group, then multiply it by $z^{-1}$. The unknown now lies in the setwise stabilizer $H_C$. After solving, multiply the answer by $z$ to recover the whole cluster entry.

   The translated entries constitute a compatible table on that cluster, since the alignment is common to them. It has $v$ rows or two rows. Apply [one](../2_groups/3_services.md#2_groups/3_services::lem::one) in the stabilizer, a section of $H\times Z$. This gives one short request. Use subset matching on the clusters themselves, with at most $4^{4a}$ subset pairs. Other intersections here use $q=1$.

6. **Return.** Project completed answers back to the parent action, preserving the actual constraints on the first coordinate. The auxiliary bases were introduced only inside a single nonabelian merge. In particular, a short wreath product is introduced only at a terminal and is never a row group for another recursive split. The bit lengths of the generators, actions, maps and row lists are $\mathfrak{q}_d^{O(1)}N^{O(1)}$ by the bounds above and compression on the original covers.

   For the natural case the split counts are polynomial in $t+1,2^a$ with a fixed polynomial for the individual arrows on the $v$ letters and at most $4a$ clusters. Thus all request counts are polynomial in $m+d+2$. Kernel and membership calculations on the presenting covers use no further intersection requests. This proves the assertion. $\blacksquare$
