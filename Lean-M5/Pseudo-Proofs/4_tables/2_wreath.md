---
namespace: 4_tables/2_wreath
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - 1_labels.md
---

# Primitive layers and alternating columns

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

3. **A large orbit.** Suppose there is an orbit of size $w>3v/4$. If its action is imprimitive, take a system of $b$ blocks of size $c$, both at least two. The setwise stabilizer of this partition in $S_w$ has index at least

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
