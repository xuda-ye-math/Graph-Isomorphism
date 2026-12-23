---
namespace: 8_restriction/1_tables
imports:
  - ../2_groups/1_presentations.md
---

# One restriction on a fixed partition

A local comparison may find an obstruction before it knows how to solve the whole problem. We can use that obstruction at once if it traps every solution in a proper coset. The restriction method and the use of four lists of local transporters come from [ADS](../references.md#references::ref::ADS). Here the underlying problem is intersection in a permutation group. Its original pairs of elements provide a way to start again after any restriction.

## Rows and their transporters

<a id="8_restriction/1_tables::def::arrows"></a>`def::arrows` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Definition (Four transporter tables).**
Let a permutation quotient $G$ act on a finite row set $I$. Use two lists $x,y$ with one symbol per row. For $u,v\in\{x,y\}$ give empty sets or cosets $A^{uv}_{ij}$ in $G$. These are the arrows from $u_i$ to $v_j$. For every third list label $w\in\{x,y\}$ require
$$
 \begin{aligned}
 g\in A^{uv}_{ij}&\ \Longrightarrow\ i^g=j, &
 1&\in A^{uu}_{ii},\\
 (A^{uv}_{ij})^{-1}&=A^{vu}_{ji}, &
 A^{uv}_{ij}A^{vw}_{jk}&\subseteq A^{uw}_{ik}.
 \end{aligned}
$$
Write $\mathcal T^{uv}(A)$ for the elements $g$ passing every row, that is, $g\in A^{uv}_{i,i^g}$ for all $i$. Call the direction $xy$ the cross comparison. A **restriction** is a certificate $\mathcal T^{xy}(A)=\varnothing$, a certificate $\mathcal T^{xy}(A)=G$, or a nonempty coset of a proper subgroup of $G$ containing $\mathcal T^{xy}(A)$. Such a coset may still contain failures.

---

<a id="8_restriction/1_tables::lem::symbols"></a>`lem::symbols` << [def::arrows](#8_restriction/1_tables::def::arrows)

**Lemma (Actions and the full-group test).**
The arrows can be read as transporters in a right action. Each of the four tables is compatible. A nonempty cross answer is $\mathcal T^{xx}(A)a$ for any one cross match $a$. It is the whole group precisely when the identity and every generator pass the cross comparison. In that case all four answers are $G$.

**Proof.**

On symbols $(u,i,g)$ identify $(u,i,g)$ with $(v,j,h)$ when $gh^{-1}\in A^{uv}_{ij}$. The arrow laws give reflexivity, symmetry and transitivity. Right multiplication on the last coordinate respects the relation, and equivalent symbols have $i^g=j^h$. Write $u_i$ for the class of $(u,i,1)$. Then $u_i^g=v_j$ holds exactly for the given arrows. One never lists the classes.

A path forward, backward and forward gives the rectangle law of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). Composing whole lists works in the same way, since each element permutes the rows. Thus multiplying by $a^{-1}$ on the right identifies the cross answer with the source subgroup. If the identity passes, the two symbols at each row coincide. All four comparisons agree, and a subgroup containing the generators is $G$. The tests use just membership in the supplied cosets by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). $\blacksquare$

---

<a id="8_restriction/1_tables::lem::images"></a>`lem::images` << [def::arrows](#8_restriction/1_tables::def::arrows)

**Lemma (One descent or independent repairs).**
Let $S\trianglelefteq G$ fix the rows pointwise. Take the image of each entry in $G/S$, retaining empty entries. This gives four transporter tables on the same rows.

1. **A failure in the quotient.** If the projected cross comparison excludes an element, any restriction returned there pulls back to a restriction in $G$.
2. **All elements pass in the quotient.** Otherwise, for each $g\in G$, row $i$ and direction $uv$ there is a computable $s_i\in S$ with $s_i g\in A^{uv}_{i,i^g}$. With $J_i^u=S\cap A^{uu}_{ii}$ the choices for that row are exactly $J_i^u s_i$.

**Proof.**

The row action factors through the quotient and the arrow laws survive taking images. A match projects to a match. In general the image of the matches can be smaller than the matches of the images.

1. **A failure in the quotient.** The full-group certificate is excluded. Pull back the empty set or the returned coset, including the kernel, by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). The index of its subgroup is unchanged. The same reasoning applies to any necessary comparison on the quotient once a failure there is known.

2. **All elements pass in the quotient.** By [symbols](#8_restriction/1_tables::lem::symbols) the projected answers are full in all four directions. For an entry $Bz$ lift the prescribed image in its image coset by lifting the image of $gz^{-1}$ inside $B$. The lift times $z$ is $s_i g$. Multiplying a second arrow by $(s_i g)^{-1}$ on the right gives exactly the possible differences $J_i^u$. Compute $B\cap S$ as a kernel by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). This calculation never asks for an intersection of two arbitrary subgroups. $\blacksquare$

---

<a id="8_restriction/1_tables::lem::fibers"></a>`lem::fibers` << [def::arrows](#8_restriction/1_tables::def::arrows)

**Lemma (Restoring a full answer).**
Let $S\trianglelefteq G$. Suppose we can find a cross match in each prescribed coset of $S$, and can generate $S\cap\mathcal T^{xx}(A)$. These procedures recover the whole cross answer using one cross match above the identity and one above each generator of $G/S$.

**Proof.**

Take $a\in S$ matching $x$ to $y$. Above each quotient generator $q$ take a cross match $a_q$. Then $a_q a^{-1}$ fixes the source and maps to $q$. These elements and the given kernel generators generate the source subgroup, since removing a word with the correct quotient image leaves a kernel element. Return that subgroup times $a$ by [symbols](#8_restriction/1_tables::lem::symbols). In particular the result is a restriction whenever the cross comparison already has a known failure. $\blacksquare$

---

## Pairs on a fixed partition

<a id="8_restriction/1_tables::def::cover"></a>`def::cover` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [def::arrows](#8_restriction/1_tables::def::arrows)

**Definition (Original blocks and the current quotient).**
Let $H\in\widehat\Gamma_d$ act faithfully on $s$ points with invariant partition $\mathcal B$. Denote the block image by $P$ and the action of the setwise stabilizer $H_\alpha$ on its block $\alpha$ by $L_\alpha$. Fix a subgroup $\widetilde G\le H^2$ whose two coordinates induce the same permutation of the blocks. Write $P_0\le P$ for their common image and $K_0$ for the kernel on blocks. Put
$$
       F_\alpha=\ker(K_0\longrightarrow L_\alpha^2).
$$
Each $F_\alpha$ is normal in $K_0$. Conjugation by $\widetilde G$ permutes the $F_\alpha$ with the blocks, and $\bigcap_\alpha F_\alpha=1$ since the two original actions are faithful.

During one search for a restriction retain this original cover. The current group and its kernel are
$$
 G=\widetilde G/R,\qquad K=K_0/R,\qquad
 R\trianglelefteq\widetilde G,\quad R\le K_0,\qquad G/K\simeq P_0.
$$
The current input consists of four tables as in [arrows](#8_restriction/1_tables::def::arrows). The row action factors through $P_0$. The rows can change during a search. The original blocks and the subgroups $F_\alpha$ stay fixed, even if some of their images in $K$ coincide. We use $D^g=g^{-1}Dg$ for conjugation.

---

<a id="8_restriction/1_tables::lem::pair"></a>`lem::pair` << [def::cover](#8_restriction/1_tables::def::cover), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Pairs of block bijections).**
Internal intersection in $H$ first uses one intersection in $P$. Unless that rejects, the remaining problem has the form
$$
       a^{-1}b=z,\qquad (a,b)\in\widetilde G,
       \qquad z\in H\ \text{fixing each block setwise}.
$$
For **any** subgroup $\widetilde G$ as in [cover](#8_restriction/1_tables::def::cover) and any such $z$, the displayed equation gives four tables with $R=1$ on the original blocks. Each entry costs at most one intersection in $L_\alpha^2$ for its source block $\alpha$, plus polynomial work on the original permutation data.

**Proof.**

1. **Agreement on blocks.** Apply [agreement](../2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement) to the two input cosets with the map to $P$. Keep the entire paired answer $\widetilde G(u_0,v_0)$. Its two entries agree exactly when $a u_0=b v_0$, which is the displayed equation with $z=u_0v_0^{-1}$. Both $u_0$ and $v_0$ have the same block permutation.

2. **An action on bijections.** Use $x_\alpha=1_\alpha$ and $y_\alpha=z|_\alpha$. A pair $(a,b)$ carries a bijection $c$ on $\alpha$ to the bijection $a^{-1}cb$ on the common image block, with both coordinate maps restricted to the indicated blocks. This is a right action since the next pair $(a',b')$ gives $(aa')^{-1}c(bb')$. The four actual transporter tables obey [arrows](#8_restriction/1_tables::def::arrows). A cross match is precisely a pair in the equation.

3. **One entry.** For $\alpha,\beta$ find a pair $t$ sending $\alpha$ to $\beta$ by orbit search, or make the entry empty. Pull the target on $\beta$ back by $t^{-1}$. Both the source $c$ and this target $c'$ lie in $L_\alpha$, since their maps are restrictions of elements of $H$ returning $\alpha$ to itself.

   Map the block stabilizer $\widetilde G_\alpha$ to its joint image in $L_\alpha^2$. In that image the condition on the local pair $(a,b)$ is
   $$
      a^{-1}cb=c'
      \quad\Longleftrightarrow\quad
      (a,b)\in(c,1)\Delta(L_\alpha)(c'^{-1},1).
   $$
   The set on the right is a translate of a conjugate of the diagonal, since its elements are $(chc'^{-1},h)$ for $h\in L_\alpha$. Intersect it with the joint image, pull back the answer inside $\widetilde G_\alpha$ and restore $t$ on the right. The lifting uses [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) and retains the whole local kernel. $\blacksquare$

---

<a id="8_restriction/1_tables::prop::restart"></a>`prop::restart` << [def::cover](#8_restriction/1_tables::def::cover), [def::arrows](#8_restriction/1_tables::def::arrows), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Proposition (Restart after a strict restriction).**
Fix the partition. Suppose a routine gives one restriction on the block tables in steps 2 and 3 in the proof of [pair](#8_restriction/1_tables::lem::pair) for every subgroup $\widetilde G$ of [cover](#8_restriction/1_tables::def::cover) and every block-fixing $z\in H$. This suffices for full intersection in $H$. At most $1+\lfloor 2\log|H|\rfloor$ searches for a restriction are needed.

**Proof.**

Retain the paired coset of [pair](#8_restriction/1_tables::lem::pair). A rejection ends the calculation. If every pair passes, the two entries of every pair agree and projection to either coordinate gives precisely the required intersection. Otherwise let the restriction be $C(a_*,b_*)$. Replace the paired coset by
$$
        C(a_* u_0,b_* v_0),\qquad z'=a_*z b_*^{-1}.
$$
For $(a,b)\in C$ the equation $(aa_*)^{-1}bb_*=z$ is exactly $a^{-1}b=z'$. No solution is lost, and $z'$ still fixes each block. The new subgroup can correlate the two coordinates even inside the kernel on blocks. Rebuild the four original tables in $C$ with $z'$ by steps 2 and 3 in the proof of [pair](#8_restriction/1_tables::lem::pair), keeping the same $H$, $\mathcal B$ and $L_\alpha$. In particular there is no need to restrict arbitrary old entries to $C$ by a further intersection in $H^2$.

Every restart at least halves the subgroup order, initially at most $|H|^2$. This gives the bound and also proves termination at a trivial subgroup. Each restart uses a compressed subgroup and one new pair of representatives by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). This is the outer repetition of the restriction argument in [ADS](../references.md#references::ref::ADS). A descent inside a single search has a different stopping rule, namely the first case of [images](#8_restriction/1_tables::lem::images) returns immediately after its one quotient call. $\blacksquare$
