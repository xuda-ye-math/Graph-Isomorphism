---
namespace: 4_tables/2_wreath
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - 1_labels.md
---

# Compatible tables by short wreath requests

We pass from an arbitrary action to primitive actions, then work through fixed chief series. The last step on a large alternating factor uses two letter columns and sign points to keep the row labels distinct.

## A fixed chief series for the abelian recursion

<a id="4_tables/2_wreath::lem::fixed"></a>`lem::fixed` << [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Fixed primitive series).**
Suppose $H$ has a primitive image of degree $b\ge2$ with chief series lifted to
$$
 H=R_0\trianglerighteq R_1\trianglerighteq\cdots\trianglerighteq R_s,\qquad F_i=R_{i-1}/R_i,
$$
where $R_s$ is the kernel on that image. Suppose a **compatible** table has $t\ge1$ rows and its row action factors through $H/R_j$ for $0\le j\le s$. Its entries are cosets in $H$ or empty and need not descend to that quotient.

The following algorithm needs at most $t^2 b^{16}$ visits including its own call. One visit is a call with its local scans and nonabelian merge requests. Children created at abelian layers are counted as separate visits. The number of parent pairs scanned at a visit is at most $st^2$ for its current row count $t$. Recursive row sets have size at most $b^4$. The returned coset consists of exactly the full matches.

**Proof.**

1. **Orbit tables.** Tabulate all pairs of orbits of $R_i$ from $i=j$ down to $0$, using at the bottom the supplied singleton entries. Every orbit partition is invariant under $H$. At a parent pair reject if no group element sends the source parent to the target. Otherwise choose such a transporter and align the children by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). All entries are available from the preceding level. At the top intersect the entries on the separate $H$-orbits.

   More explicitly, a stored entry between two orbits consists of the elements carrying the first orbit bijectively to the second and satisfying every original row of the first orbit. This is the invariant of the bottom-up calculation. The orbit of $R_j$ through any row is a singleton by the factorization hypothesis. At a higher level, one element must work on all children of the source parent. This is exactly a match in the child table. If a level does not merge any children, carry its entries through unchanged.

   At a nonabelian layer request one match of the aligned child entries in the parent stabilizer for this pair of parents. In that merge the multiplicity of the simple factor is at most $3\log b$ by [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive).

2. **Abelian layers.** At an abelian layer fix a child $C_0$ and try its at most $|F_i|$ possible target children. Align by a lift in the parent stabilizer. Require the resulting element to fix $C_0$.

   Use the whole set $F_i$ as rows, with $f$ representing $C_0^f$. Each child is represented, possibly more than once. For feasible $h$,

   $$
                      (C_0^f)^h=C_0^{h^{-1}fh}.
   $$

   Conjugation by $H$ on $F_i$ factors through $H/R_{i-1}$ because $F_i$ is abelian. For each $f,f'$ take the aligned entry for $C_0^f,C_0^{f'}$ and intersect it with $H_{C_0}$ and with the transporter for $h^{-1}fh=f'$. The definition of $C_0^f$ is independent of the lift since $C_0$ is an $R_i$-orbit. The displayed identity holds for $h$ fixing $C_0$. In general it would carry an additional change of the reference child.

   If several values of $f$ represent the same child, a feasible $h$ sends all of them to representatives of the same target child. Conversely every child has a representative because $R_{i-1}$ acts transitively on the parent. There is no extra constraint from the repetitions. Each of the three entry conditions composes around an inverse, so the resulting table is compatible. Recurse with $j'=i-1$ using the original $H$ and the same series. Undo the alignment and combine all branches.

3. **Cost.** There are at most $t^2$ parent pairs at each level. If a call on $t$ rows visits at most $t^2 C_j$ nodes, we may take

   $$
    C_j=1+\sum_{\substack{i\le j\\ F_i\text{ abelian}}}|F_i|^3 C_{i-1}
        =\prod_{\substack{i\le j\\ F_i\text{ abelian}}}(1+|F_i|^3)
        \le \prod_{\substack{i\le j\\ F_i\text{ abelian}}}|F_i|^4\le b^{16}.
   $$

   A call on one row at $j=0$ needs one visit. More generally at $j=0$ every row is fixed and only intersections remain. At level $i$ each of the at most $t^2$ pairs produces at most $|F_i|$ child-target choices, each on $|F_i|$ rows. This gives the cube in the recurrence. Ordering the abelian indices increasingly, adding one index multiplies the accumulated bound by $1+|F_i|^3$.

   The product of the abelian chief-factor orders equals the product of the abelian composition-factor orders of the primitive image. It is at most $b^4$ by [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive). This bounds both the largest row set in a recursive call and the final fourth power $b^{16}$. $\blacksquare$

---

## An action on short labels for the nonabelian layers

<a id="4_tables/2_wreath::lem::support"></a>`lem::support` << [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (A canonical alternating support).**
Let $U\le A_v$ with $7\le v\le d$ and $[A_v:U]\le t$. There is a canonical subset $X$ such that
$$
         A_X\le U,\qquad |[v]\setminus X|=O(1+\log t).
$$
It is found in polynomial time in the natural action, and is carried to the corresponding subset under relabeling.

**Proof.**

1. **Three-cycle supports.** Take the hypergraph of triples supporting three-cycles in $U$. Each nonsingleton component supports its full alternating group. Indeed alternating groups on intersecting sets of size at least three generate the alternating group of the union. For two shared letters one can adjoin letters one at a time by a three-cycle with two old letters, using both orientations and conjugation by the old alternating group.

   For one shared letter, conjugate a three-cycle containing that letter and two letters in the first set by an even permutation on the second set moving the shared letter. This gives a second shared letter. This argument also proves that every alternating support of size at least three lies inside a component. Take the unique component of size greater than $3v/4$ if there is one, and take $X=\varnothing$ otherwise.

2. **Small orbits.** If all orbits of $U$ have size at most $3v/4$, some union of orbits has size between $v/4$ and $3v/4$. Take one such orbit or accumulate smaller orbits until reaching $v/4$. Its stabilizer has index at least $2^{v/4}$ in $A_v$, by the binomial coefficient bound for the smaller side. This suffices.

3. **A large orbit.** Suppose there is an orbit of size $w>3v/4$. If its action is imprimitive, take a system of $b$ blocks of size $c$, both at least two. The block stabilizer in $S_w$ has index at least

   $$
                     \left(\frac{\binom{2c}{c}}{2}\right)^{\lfloor b/2\rfloor}
                            \ge 2^{w/6}.
   $$

   Pair up blocks and repartition their unions independently. The inequality follows from $\binom{2c}{c}\ge 2^c$ and $\lfloor b/2\rfloor\ge b/3$. For a primitive image missing $A_w$, [Maroti](../references.md#references::ref::Maroti) gives order at most $4^w$. In each case bounding the action on the remaining letters by $(v-w)!$ and allowing a factor two gives $v=O(1+\log t)$.

   If the image contains $A_w$, the subgroup of $U$ fixing the complement pointwise has image containing $A_w$ as well. Otherwise its image meets the simple $A_w$ trivially by normality, making $A_w$ a section of $S_{v-w}$, which is impossible by order. Here $w\ge6$. The orbit then lies in $X$. Its set stabilizer has index $\binom v{v-w}\ge2^{v-w}$ in $A_v$. This proves the bound in all cases. Use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) for the triple membership tests. $\blacksquare$

---

<a id="4_tables/2_wreath::def::columns"></a>`def::columns` << [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [4_tables/1_labels::def::labels](1_labels.md#4_tables/1_labels::def::labels), [4_tables/1_labels::def::natural](1_labels.md#4_tables/1_labels::def::natural)

**Definition (One nonabelian merge).**
Let $D',D$ be normal in the acting group with chief factor $F=D/D'=T^a$. In a $D$-orbit $B$ the children are the $D'$-orbits. Write $H_B$ for the parent stabilizer. For a chosen child $C_0$ put $L=(H_B)_{C_0}$, $M=(D\cap L)/D'$ and $t=[F:M]$. Thus $H_B=LD$ and children correspond to the right cosets $Mx$.

Use the group and action
$$
\widetilde H=\{(h,l)\in H_B\times L:l^{-1}h\in D\},\qquad
x\longmapsto l^{-1}xh=(l^{-1}xl)(l^{-1}h)\pmod {D'} .
$$
The group is generated by the diagonal copy of $L$ and $D\times1$. Write $Z$ for its image on $F$, and $S$ for the stabilizer in $Z$ of the child $M$. The child label of $Mx$ is $S\tau_x$, where $\tau_x$ denotes right translation by $x$. Use the joint image in $H_B\times Z$ to keep both the given constraints and the label action.

To see the two roles of a pair, write a child as $C_0^x$ with $x\in D$. The point of $F$ representing it is sent to $l^{-1}xh$ modulo $D'$. Since $C_0^{l^{-1}}=C_0$, its new child is $C_0^{xh}$. Thus the first coordinate determines the actual movement of the children, while the second lets us write that movement on the simple factors. The generators suffice because $(h,l)=(l,l)(l^{-1}h,1)$.

When $T=A_v$ with $v\ge7$, use two columns of letters per factor. On a coordinate carried from $i$ to $j$, the maps $\tau_i,\tau_i f_j$ of the two columns are specified by
$$
z_i\longmapsto\tau_i^{-1}z_i\tau_i f_j,\qquad f=l^{-1}h\bmod D',\qquad \tau_i\in S_v .
$$
Order the letters in each column. Give each column a separate two-point cluster that moves with it and swaps the points exactly when the letter map is odd in these orders.

---

<a id="4_tables/2_wreath::lem::active"></a>`lem::active` << [def::columns](#4_tables/2_wreath::def::columns)

**Lemma (Restriction preserving the complete label).**
In the alternating case of [columns](#4_tables/2_wreath::def::columns) let $S\le Z$ be the stabilizer of the child $M$. There is an $S$-invariant active set $A$ with $O(1+\log t)$ points in each of the $4a$ clusters, including the sign clusters. The labels $S\gamma$ remain distinct when replaced by the sets of their restrictions to $A$. Equality after any transport is also preserved.

**Proof.**

1. **Local supports.** Put $U_i=M\cap A_v^{(i)}$. Its index in its own factor is at most $t$, since its cosets inject into the cosets of $M$. Compute the sets $X_i$ of [support](#4_tables/2_wreath::lem::support). For the membership tests one can use lifts of the factor elements in $D$ and test membership in the stabilizer of the chosen child. No intersection of arbitrary subgroups is involved.

2. **Invariance.** The group $S$ is generated by the conjugations of $L$ and the right translations by elements of $M$. For each $m\in U_i$, conjugation by a lift in $D\cap L$ gives the pair $(m,m)$ in the two columns of this factor only. Translation by $m$ gives $(1,m)$. Thus $S$ contains the independent alternating groups on $X_i$ in each of the two columns, with all other points fixed. In particular these actions do not move the sign points.

   The first column maps induced by $L$ carry $X_i$ to $X_j$, because $L$ normalizes $M$ in its action on $F$. Every translation from $M$ has components normalizing the corresponding $U_i$, by conjugation inside $M$. The second column maps therefore carry the same sets to the corresponding ones. Take all sign points and just the letters outside $X_i$ in each column as $A$. This set is $S$-invariant and has the claimed size.

3. **Recovering a label.** If two restricted labels overlap, choose representatives agreeing pointwise on $A$. Their quotient in the right-action order fixes $A$ pointwise. In particular it preserves every individual column and acts evenly there by the sign points. It fixes the letters outside $X_i$. Thus it lies in the independent alternating product just exhibited, so the labels are equal.

   Right multiplication simply postcomposes the restricted maps. Applying the same argument after this operation proves the last assertion. This injectivity and equivariance permit starting the sparse recursion with the active set in place of the full label domain. $\blacksquare$

---

## Assembly over the block tree

<a id="4_tables/2_wreath::thm::tables"></a>`thm::tables` << [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [def::columns](#4_tables/2_wreath::def::columns)

**Theorem (Short requests for explicit actions).**
For $H\in\widehat\Gamma_d$ and any compatible table in an explicit action of $H$ or a section of $H$, the matching coset can be obtained using
$$
               \mathfrak{q}_d^{O(1)}N^{O(1)}
$$
work and as many requests of short length over $H$. Each request has compressed size $\mathfrak{q}_d^{O(1)}N^{O(1)}$. No auxiliary group from one elementary merge is carried as a new base group into a further merge.

**Proof.**

1. **Arbitrary actions.** In each orbit construct a tree of blocks. At a nonsingleton block take a maximal proper block system under its setwise stabilizer by [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks). The stabilizer acts transitively there, since every transporter between its points must preserve that block. Transport the chosen subdivision to all translates. This is well defined by its invariance under the stabilizer.

   Compute complete answers between pairs of blocks bottom up. Use the aligned child entries and [fixed](#4_tables/2_wreath::lem::fixed) for the primitive image of the block stabilizer, with the entire chief series of the primitive image and its last index $j=s$. The chief series is obtained by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). The entries have already been computed, so their costs add. Intersect the results over the original orbits. The empty domain imposes no restriction.

2. **Series.** Each primitive image of degree $b$ has total nonabelian multiplicity at most $3\log b$ and abelian order product at most $b^4$ by [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive). Apply the $b^{16}$ visit estimate of [fixed](#4_tables/2_wreath::lem::fixed) separately at each block pair. The block trees have fewer than twice as many nodes as original points. Each internal intersection in the preliminary alignments is a short request with $q=1$ and trivial $Z$. Work on a section by taking full preimages.

   A nonabelian merge uses entries already available. Hence there are polynomially many visits, with $a=O(\log N)$ and $t=N^{O(1)}$ for the multiplicity and child count in a nonabelian merge.

3. **Image.** Use [columns](#4_tables/2_wreath::def::columns). The pairs act in the stated right order, inducing on children the permutation of $h$ because $l$ fixes $C_0$. The stabilizer $S$ is generated by the $L$ conjugations and the right translations by $M$. Thus the labels are distinct exactly on distinct children. Find representatives by orbit search with lifts in $D$. Pull each child entry back through the first projection, which is onto $H_B$.

   In particular, with $\tau_x$ a right translation, $S\tau_x=S\tau_y$ if and only if $\tau_x\tau_y^{-1}\in S$, or $xy^{-1}\in M$. This is precisely $Mx=My$. The first projection is onto since $H_B=LD$. To impose a child entry in the joint image, lift its generators and representative through this projection and include the projection kernel. Discarding that kernel could exclude some admissible label movements.

   Keep the joint image in $H_B\times Z$ and use the second projection to move labels. Here $Z$ is an image of a subgroup of the product of two sections of $H$. It is in $\widehat\Gamma_d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Each coordinate of a translation can be recovered from its conjugation on that simple factor since the factor is centerless. Obtain the actions by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). The degree of $Z$ is at most $\mathfrak{q}_d^{O(1)}(1+\log N)$.

   For a factor outside the alternating case use $a$ copies of $T$ as clusters. The action is faithful since the image of the identity tuple recovers the translation, after which single-coordinate inputs recover the factor permutation and local automorphisms. Each local map belongs to the holomorph of $T$, of order at most $|T|^3=\mathfrak{q}_d^{O(1)}$ by two-generation<sup>[GK](../references.md#references::ref::GK)</sup> and [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters). Use [sparse](1_labels.md#4_tables/1_labels::thm::sparse) on the $a$ clusters. The cost and number of calls are $2^{O(a)}\mathfrak{q}_d^{O(1)}N^{O(1)}$. All intersections on this joint image are short requests with $q=1$ by taking full preimages.

4. **Natural letters.** In the alternating case the graph of $z_i$ is transported by

   $$
   (b,b^{z_i})\longmapsto (b^{\tau_i},b^{z_i\tau_i f_j}).
   $$

   This gives precisely the prescribed coordinate map. The identity tuple and single-coordinate inputs again determine the translation, factor permutation and automorphisms. The conjugators on letters are unique by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). Thus the columns give a faithful action and the sign clusters respect multiplication.

   Use [active](#4_tables/2_wreath::lem::active) with empty common set in [split](1_labels.md#4_tables/1_labels::lem::split). The ordinary columns and the sign clusters are two separate systems. An active orbit of the current subgroup meets clusters in only one of these systems, always in the same number of points per cluster. If it meets $s$ clusters in $w$ points each, use weight $3(s-1)+3w$ from [natural](1_labels.md#4_tables/1_labels::lem::natural).

   For $s>1$ split its clusters in half and otherwise split the active points in half when $w>1$. The log index is at most $s$ or $w$, respectively, and is paid by the drop in the weight. The initial maximum weight is $O(a+1+\log t)$ by the active set bound. Descendant row expansion and node counts are therefore $2^{O(a)}(t+1)^{O(1)}$ times polynomial factors. The setwise stabilizers and split transversals can be found by subset orbit enumeration within this allowance. The proof uses only the current active points. No previously omitted letters are reinstated in a split.

5. **Terminal.** With one active point the images of that point distinguish the labels on either side by the common restriction property. Add dummy rows on all other points as in [terminal](1_labels.md#4_tables/1_labels::lem::terminal). For a proposed pair of clusters take a genuine transporter between them and align the target, rejecting unreachable pairs. Work in the stabilizer of the source cluster.

   This terminal is the one place where using the full cluster size in the natural subset algorithm could introduce an unwanted factor. Instead, for a source cluster $C$ and target $C'$ choose $z$ with $C^z=C'$. For $b,b'\in C$ use the entry $T_{b,(b')^z}$ intersected with $H_Cz$ in the current label group, then multiply it by $z^{-1}$. The unknown now lies in the setwise stabilizer $H_C$. After solving, multiply the answer by $z$ to recover the whole cluster entry.

   The translated entries constitute a compatible table on that cluster, since the alignment is common to them. It has $v$ rows or two rows. Apply [one](../2_groups/3_services.md#2_groups/3_services::lem::one) in the stabilizer, a section of $H\times Z$. This gives one short request. Use subset matching on the clusters themselves, with at most $4^{4a}$ subset pairs. Other intersections here use $q=1$.

6. **Return.** Project completed answers back to the parent action, preserving the actual constraints on the first coordinate. The auxiliary bases were introduced only inside a single nonabelian merge. In particular, a short wreath product is introduced only at a terminal and is never a row group for another recursive split. The bit lengths of the generators, actions, maps and row lists are $\mathfrak{q}_d^{O(1)}N^{O(1)}$ by the bounds above and compression on the original covers. All factors $2^{O(a)}$ are polynomial in $N$. This proves the assertion. $\blacksquare$
