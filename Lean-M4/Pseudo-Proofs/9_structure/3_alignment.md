---
namespace: 9_structure/3_alignment
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/4_mass.md
  - ../2_groups/5_compact.md
  - ../4_tables/4_match.md
  - ../8_height/1_prices.md
  - ../8_height/2_linear.md
  - ../8_height/3_closure.md
  - 1_matching.md
  - 2_layers.md
---

# Alternating supports and independent restorations

Only the second stage can retain a large alternating group on almost all letters. On these supports we link the maps across rows, keeping the original correlations by two quotient restorations. Then we impose the same individual projections on both sides.

## Alternating support at a row

<a id="9_structure/3_alignment::def::setting"></a>`def::setting` << [9_structure/2_layers::def::aligned](2_layers.md#9_structure/2_layers::def::aligned), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential), [9_structure/2_layers::def::schedule](2_layers.md#9_structure/2_layers::def::schedule), [8_height/2_linear::def::large](../8_height/2_linear.md#8_height/2_linear::def::large)

**Definition (Alternating stage).**
Take the second-stage nonabelian intersection of [projection](2_layers.md#9_structure/2_layers::lem::projection). For brevity write its two sides as $A,Bz$ with $z$ of trivial top, and the top as $Q_0$. Every row $O$ consists of positions of alternating type II $T=A_t$, so $t>2^{41}$ by [crossing](../8_height/1_prices.md#8_height/1_prices::lem::crossing). Identify each position with a set of $t$ natural letters. All isomorphisms of the simple groups are carried by unique bijections of their letters by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer).

For a subgroup $C_O\le P_O$ and an orbit $D$ of $C_O$ on $O$, write $J=C_D$ for its restriction to the letter sets over $D$. This includes $D=O$ when $C_O=A_O$ or $B_O$, since those groups are transitive by [projection](2_layers.md#9_structure/2_layers::lem::projection). Put $R_D=J\cap A_t^D$, with the position permutation required to be the identity in this intersection. Thresholds $\alpha$ will be $\lambda$ or $\lambda_2$.

---

<a id="9_structure/3_alignment::lem::alternative"></a>`lem::alternative` << [def::setting](#9_structure/3_alignment::def::setting), [8_height/2_linear::def::large](../8_height/2_linear.md#8_height/2_linear::def::large), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential)

**Lemma (Three possibilities at a threshold).**
At a nontrivial $J=C_D$ from an original parent $i$, exactly one of the following cases applies.

1. No coordinate projection of $R_D$ has large support at threshold $\alpha$. Then $h(J)\le j_i-1$.
2. The maximal supports $X_u$ have common size $s>\alpha t$ and $Y=\prod_{u\in D}A_{X_u}$ is not contained in $J$. Then $\varphi(J)\le\Phi-\delta$.
3. The same maximal supports exist and $Y\le J$. Put $M=J/C_J(Y)$ and $D_0=J/Y$. These quotients are jointly faithful on $J$. The group $M$ has unique minimal normal subgroup $Y$ in its inner image, and

   $$
       h(D_0)\le j_i-1,\qquad
       \tau(D_0)\le |D|(10(t-s)+11),\qquad
       \tau(J)\le (1+2(1-\alpha))\tau(M).
   $$

**Proof.**

1. **Absence of support.** The position permutation image of $J$ has height at most $j_i-\varpi(A_t)$ by [rows](2_layers.md#9_structure/2_layers::lem::rows). Its kernel modulo $R_D$ is contained in a product of sign groups. If a coordinate projection of that kernel contained a large $A_X$, perfection would put $A_X$ in the corresponding projection of $R_D$. Thus each image of the position kernel has height at most $\varpi(A_t)-1$ by [proper_alt](../8_height/2_linear.md#8_height/2_linear::lem::proper_alt). Apply [height](../8_height/3_closure.md#8_height/3_closure::thm::height).

   To see the implication about perfection, let $K$ be that position kernel. The map taking signs in every coordinate has kernel $R_D$. The quotient of any coordinate image of $K$ by the image of $R_D$ there is therefore abelian. A supported $A_X$ with $|X|>\alpha t$ is perfect, so it would be contained in the image of $R_D$. This contradicts case 1. The coordinate images have the stated height bound and $K$ is a subgroup of their product. Adding the position height gives $(\varpi(A_t)-1)+(j_i-\varpi(A_t))=j_i-1$.

2. **Linked supports within a row.** By normality of $R_D$ and transitivity on $D$, existence at one coordinate gives the maximal supports at every coordinate, of common size by [maximal](../8_height/2_linear.md#8_height/2_linear::lem::maximal). The group $J$ normalizes $Y$. The quotient $R_D/(R_D\cap Y)$ embeds in a product of groups $S_{t-s}\times C_2$, using complementary letters and signs. No subgroup of this product has $A_s$ as a composition factor, by order at each coordinate.

   The projection of $R_D\cap Y$ at each position is normal in the projection of $R_D$ and contained in $A_{X_u}$. It is all of $A_{X_u}$, since otherwise it is trivial by simplicity and the missing simple section would occur in the preceding quotient. By [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals) the intersection is a product of diagonals of common width. Here $J\cap Y=R_D\cap Y$, so the width is at least two.

   More explicitly, on one coordinate the projection of $R_D$ contains $A_{X_u}$. The image of $R_D\cap Y$ is normal in that projection and is contained in $A_{X_u}$. If it were trivial, the full coordinate projection would be an image of $R_D/(R_D\cap Y)$ and would contain $A_s$ as a section. Filtering the latter quotient by successive coordinate kernels excludes this, because $2(t-s)!<s!/2$ here. Thus every projection is full on its support. Transitivity carries the diagonal classes to one another. In case 2 width one would give $Y\le J$, so every width is at least two.

   The group $JY$ lies in the restriction of $C_OF_O$ to $D$, a section of $P_O$. Hence $\tau(JY)\le\tau(P_i)$ and also $\tau(JY)\le4|D|\tau(A_t)$ by [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size). The width gives

   $$
         \tau(J)\le\tau(JY)-|D|\tau(A_s)/2\le(15/16)\tau(JY),
   $$

   Indeed $J/(J\cap Y)\simeq JY/Y$, so the lost mass is $\tau(Y)-\tau(J\cap Y)$. The latter intersection has at most $|D|/2$ diagonal factors. Since both alternating masses equal their linear caps and $s>\lambda t$, one has $\tau(A_s)\ge\tau(A_t)/2$. The saving is at least $|D|\tau(A_t)/4\ge\tau(JY)/16$. The original height does not increase, and $\log(16/15)>\delta$. This proves the drop.

3. **Independent supports.** Here $M$ is the induced action on the support letters. This follows by conjugation, since an element acting trivially on $Y$ fixes every support letter and every position. The centralizer intersects $Y$ trivially. The group $M$ contains the inner product and acts transitively on its simple factors, so uniqueness follows as in [rows](2_layers.md#9_structure/2_layers::lem::rows).

   Record the positions, the complementary-letter maps and the signs on the support letters. The kernel of these records is $Y$. The position height has the bound used in part 1. The complementary actions and signs have height at most $\varpi(A_t)-1$ by [crossing](../8_height/1_prices.md#8_height/1_prices::lem::crossing) with $t-s\le\lambda_2t$, or by small size. This proves the height bound for $D_0$.

   The position cost is at most $10|D|$, and the local residual cost at most $10(t-s)+1$ at each position. Also $\tau(M)\ge |D|\tau(A_s)$ and $\tau(A_s)=10s-13$ here. Joint faithfulness gives

   $$
        \frac{\tau(J)}{\tau(M)}
            \le 1+\frac{10(1-\alpha)t+11}{10\alpha t-13}
            \le 1+2(1-\alpha).
   $$

   To check the last inequality, set $e=1-\alpha$, so $2^{-20}\le e\le2^{-10}$. After clearing the positive denominator it suffices that $10e(1-2e)t\ge11+26e$. This holds since $t>2^{41}$. The estimate for $\tau(J)$ uses the injection $J\hookrightarrow M\times D_0$ with kernel $C_J(Y)\cap Y=1$. $\blacksquare$

---

## Main links and the expanded sides

<a id="9_structure/3_alignment::def::main"></a>`def::main` << [def::setting](#9_structure/3_alignment::def::setting), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential)

**Definition (Main links of one side).**
Apply [alternative](#9_structure/3_alignment::lem::alternative) with $J=A_O$ and threshold $\lambda$ on the first side. Call a row marked when case 3 holds. On a marked row use $Y_O,M_O,D_O$ for $Y,M,D_0$. The maps on the sets $X_u$ are the main maps. The top kernel $K_A$ of $A$ has a jointly faithful list of projections to $M_O,D_O$ on marked rows and to $A_O$ on all other rows.

Group equal projection kernels on this list. Select a whole class if its kernel is minimal by inclusion and every member is a main projection. Use each selected class as a part of linked rows and take every remaining row as a singleton. These choices are invariant under $Q_0$ by transport of the kernels. Apply the same definition to the second side.

---

<a id="9_structure/3_alignment::lem::links"></a>`lem::links` << [def::main](#9_structure/3_alignment::def::main), [def::setting](#9_structure/3_alignment::def::setting), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential)

**Lemma (Selected and unselected rows).**
Each selected class has a pure independent diagonal product of the corresponding $Y_O$ in $K_A$, fixing all other letters. Its main maps are identified by natural bijections of positions and support letters. For every unselected nontrivial row one has $\varphi(A_O)\le\Phi-\delta/2$.

**Proof.**

1. **Selected rows.** Apply [minimal](2_layers.md#9_structure/2_layers::lem::minimal) to the jointly faithful list. Each selected main projection has the required unique minimal normal subgroup by [alternative](#9_structure/3_alignment::lem::alternative). Killing all residual $D_O$ makes the diagonal lifts pure alternating elements on the supports. Other list values are trivial. Each isomorphism of main images carries one unique minimal normal subgroup to the other. On the simple factors it is a permutation of the factors and a family of natural letter bijections by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). Since the main groups act faithfully by conjugation on those products, the same identifications intertwine the main actions.

   The main isomorphism is supplied by the two projections of the same kernel. Lift generators of a support factor through the first projection and project to the other row. Equality of kernels makes this independent of the lifts. The nontrivial coordinate there identifies the target factor. Try each image of one letter, propagate along the generator actions and check equivariance on all letters. This recovers the bijection without a search for an abstract group isomorphism.

2. **Unmarked rows.** Unmarked rows already satisfy the asserted bound by cases 1 and 2 of [alternative](#9_structure/3_alignment::lem::alternative). At an unselected marked row the projection $M_O$ is a quotient of some residual $D_{O'}$, some unmarked $A_{O'}$, or a proper quotient of another $M_{O'}$. Indeed its kernel either coincides with a non-main kernel in the class or properly contains a kernel from the list. A nontrivial kernel in the last case contains the unique minimal subgroup $Y_{O'}$, so the quotient factors through $D_{O'}$. It follows that $\varphi(M_O)\le\Phi-\delta$ using the original parent maximum.

   Since $A_O$ embeds into $M_O\times D_O$ its height is bounded by the larger of these heights. When that bound comes from $D_O$, use $h(D_O)\le j_i-1$ and $\tau(A_O)\le\tau(P_i)$. Otherwise the relative mass estimate in [alternative](#9_structure/3_alignment::lem::alternative) adds at most $\log(1+2(1-\lambda))<\delta/2$ to $\varphi(M_O)$. This proves the claim. $\blacksquare$

---

<a id="9_structure/3_alignment::prop::expand"></a>`prop::expand` << [def::main](#9_structure/3_alignment::def::main), [9_structure/1_matching::def::ordinary](1_matching.md#9_structure/1_matching::def::ordinary), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential)

**Proposition (Expansion and two restorations).**
At a fixed top enlarge $A$ to $\widehat A$ by requiring each full row map to come from a lift in $A$ and the main maps on each selected class to come from one common lift there. All other choices are independent. Define $\widehat B$ likewise. Given the expanded intersection $\widehat A\cap\widehat Bz$, imposing both original sides uses at most two ordinary C children. The local potentials of either such child are at most $\Phi-\delta/2$, and the mass is at most four times the sum of the participating parent masses.

**Proof.**

1. **Expanded conditions.** The expanded conditions are closed under products and inverses by composing the indicated lifts separately. To generate the kernel use the full projections independently on unselected rows. On a selected class lift generators of its common main projection. Include the kernels on the main values independently on each row. These operations are exact by the definition of the enlargement. Add any lifts of the top generators in $A$.

   Let $Y_A$ be the product of the pure independent diagonals of [links](#9_structure/3_alignment::lem::links). It lies in $A$ and is normal in $\widehat A$, since the common main maps conjugate the diagonals compatibly and all remaining letters are fixed by them. The quotient $\widehat A/Y_A$ embeds in the records of the top, the $D_O$ on selected rows and the $A_O$ on unselected rows. Indeed a kernel element of these records can only have $Y_O$ values on selected rows, and the links there impose exactly $Y_A$.

   At top identity on a selected class, an element with all $D_O$-coordinates trivial lies in $Y_O$ at each row, so it is supported only on the main sets. The main tuple must come from one original lift. At one row its value in $Y_O$ determines every other main value in that class by [links](#9_structure/3_alignment::lem::links). Conversely every such diagonal value belongs to the original subgroup. Taking all selected classes and fixing the unselected rows therefore gives exactly $Y_A$.

2. **Independent copies.** Adjoin independent copies of the indicated kernel factors over the top. On these alternating rows $Y(A_t)$ is the original set of natural letters by [compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact). A concrete cover keeps the top domain and uses these same letters for each row with independent lifts of the $A_O$ and the simultaneous top lifts. The top lifts normalize this product, permuting the individual factors, since they conjugate their original row projections to one another. Their top kernel already lies in the product.

   On selected rows divide out the individual $Y_O$ by the denominator. The intersection of this denominator with $\widehat A$, viewed in the row action before quotienting, is precisely $Y_A$ by the common main maps. The action on the original letters therefore suffices even if the residual quotient has no such faithful action. A trivial-top lift fixing the letters of one row has trivial image there.

3. **Restoring the original constraints.** In the enlarged quotient intersect the image of the expanded answer with the image of $A$. The embedding of $\widehat A/Y_A$ into this quotient need not be onto. The intersection is contained in the image of the expanded answer, so pull back there, multiply on the right by $z^{-1}$, do the same for $B$ and translate back. Since each removed diagonal group belonged to its original side these restorations are exact. The local estimates follow from [alternative](#9_structure/3_alignment::lem::alternative), [links](#9_structure/3_alignment::lem::links) and the sum of $\tau(P_O)\le4|O|\tau(A_t)$ on disjoint rows by [rows](2_layers.md#9_structure/2_layers::lem::rows). $\blacksquare$

---

## Imposing individual constraints

<a id="9_structure/3_alignment::def::restrictions"></a>`def::restrictions` << [def::main](#9_structure/3_alignment::def::main), [9_structure/1_matching::def::rows](1_matching.md#9_structure/1_matching::def::rows), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Definition (Individual constraints).**
On an expanded side of [expand](#9_structure/3_alignment::prop::expand), allow a coset restriction on the top. For each specified image of a row $i$, allow a coset restriction on the pair $(q,x_i)$ of the top and the full local map. Empty entries are allowed. The entries must be closed under the ternary composition of composable maps around a middle inverse. Products of local maps follow the rule of [rows](1_matching.md#9_structure/1_matching::def::rows). We identify fibers by actual transporters in the full ambient row action.

---

<a id="9_structure/3_alignment::lem::one"></a>`lem::one` << [def::restrictions](#9_structure/3_alignment::def::restrictions), [9_structure/1_matching::def::available](1_matching.md#9_structure/1_matching::def::available), [9_structure/1_matching::def::ordinary](1_matching.md#9_structure/1_matching::def::ordinary)

**Lemma (Restricting one side).**
The full coset on an expanded side subject to individual constraints can be computed using polynomially many table and available-product operations. It needs no ordinary child. This also holds for a right translate of the expanded side, with all row transporters taken in the corresponding translate of the original side.

**Proof.**

1. **Root parameters.** Write $A$ for the original side subgroup and $\widehat A z$ for the expanded coset under consideration. Take $z=1$ when working in the subgroup itself. A row map or a linked tuple of main maps is available before the extra constraints if it comes from the corresponding row or main projection of $A z$ at the prescribed top. This follows by multiplying the expansion rules by $z$ on the right.

   Treat every selected source class separately, and use singleton parts for the unselected rows. Choose a root $c$ of a selected class. For each specified target root form the pairs $(q,x_c)$ from $A z$. Denote the stabilizer of the row index $i$ in $A$ by $A_{(i)}$. If $t\in A z$ takes $c$ to that root, all such transporters form $A_{(c)} t$. Project this coset on the top and the root value and intersect with the root and top constraints by [top](1_matching.md#9_structure/1_matching::lem::top). The root value is a full row map. A singleton without a link needs only its full row constraint and the top restriction.

2. **Values determined by the root.** A root parameter gives the main map on every other row $i$ in the class. Lift it in $A z$ and read that map. The difference of two lifts has trivial top and identity map on the entire root row. Its main value at every linked row is the identity by [links](#9_structure/3_alignment::lem::links). Thus the main maps are independent of the lift. With a specified movement of $i$, use the homogeneous map on the source stabilizer and its translate on the transporter. These maps are computed from a representative, generators and lifts by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps).

3. **Feasibility.** For $i\mapsto j$ choose $t\in A z$ making this movement, declaring the entry empty if none exists. Intersect the full pairs from this actual transporter $A_{(i)} t$ with the extra row constraint, before projecting. Write $B_i^+$ for the image of the row stabilizer $A_{(i)}$ on the entire row. It preserves the family of original main sets in that row. Its induced action $M_i^+$ on these sets and their letters is a section of the local group.

   To compare the main maps use the same alignment on the root-implied value and on the permitted full pairs. In particular for $g\in A z$ with $i^g=j$ form

   $$
       (\pi(g),x_i(g))(\pi(t),x_i(t))^{-1}
           =(\pi(g t^{-1}),x_i(g t^{-1})).
   $$

   The product on the right is evaluated at a member of $A_{(i)}$, since the common right factors $z$ cancel and both movements end at $j$. Only now restrict the row value to the main sets. The target identification can have moved the original main letters, and the row stabilizer can have nontrivial top. These are the reasons for using an actual transporter in $A z$ and for using $M_i^+$.

   After alignment let $\psi_i$ send a root parameter at the specified row image to its induced top and main value. Let $S_{ij}$ be the allowed pairs after the same projection. Both images lie in $Q_0\times M_i^+$. Intersect $\operatorname{im}\psi_i$ with $S_{ij}$ by [top](1_matching.md#9_structure/1_matching::lem::top) and pull the intersection back along $\psi_i$, using the homogeneous homomorphism and coset translates. For three compatible parameters the lifts in $A z$ composed around a middle inverse give the required root lift. The three permissible full maps at $i$ compose in the same way, giving ternary closure.

   Align the target class by a representative. Apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) in the parameter subgroup to all its rows together. The parameter group stays in the top times one local group throughout. At every surviving parameter, independently lift each main map to an allowed full row map, retaining the root value itself. These lifts meet the expansion conditions exactly. Include the kernel at fixed top and main value of each independent lift.

4. **Assembly.** For a prescribed class image take the union of successful root branches after projecting to the top. These entries are compatible cosets by the composition argument of [partial](1_matching.md#9_structure/1_matching::lem::partial) applied on one side with the individual constraints. Use [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) for unions and [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) for the class matching. Recover an assignment for a representative and each source generator times it. Take differences and adjoin the local kernels.

   At top identity every homogeneous choice fixes the root index, hence it carries a branch representative to another member of the same branch. Thus one successful branch in each class gives its entire kernel by taking differences of lifts at fixed top. Independence at fixed top supplies the full global kernel. The computations have included the translate at every movement. $\blacksquare$

---

## Aligning the projections

<a id="9_structure/3_alignment::def::common"></a>`def::common` << [def::restrictions](#9_structure/3_alignment::def::restrictions), [def::setting](#9_structure/3_alignment::def::setting)

**Definition (Common row projections).**
Two restricted expanded cosets have common projections if the top cosets coincide and, at every pair of source and target rows, their possible pairs of top and full row map coincide. This is a condition on actual projections of the restricted cosets, including empty entries.

---

<a id="9_structure/3_alignment::prop::align"></a>`prop::align` << [def::common](#9_structure/3_alignment::def::common), [9_structure/1_matching::def::ordinary](1_matching.md#9_structure/1_matching::def::ordinary)

**Proposition (Common projections by decreasing the two sides).**
One can reject or impose common projections without losing any solution, in polynomially many applications of [one](#9_structure/3_alignment::lem::one) and available intersections. After a common right translation the problem has the form
$$
                    A_1\cap B_1z_1,\qquad \pi(z_1)=1,
                    \qquad \pi(A_1)=\pi(B_1)=Q_1 .
$$
The projections of the two top kernels on each row $O$ coincide in a group $C_O$, and $x_O(z_1)\in C_O$. At fixed $q\in Q_1$ the image of every $C_O$-orbit of positions is determined by $q$.

**Proof.**

1. **Top projections.** Compute the current top projections and all possible pairs of top and full row value from actual stabilizers and transporters. Intersect corresponding entries on the two sides by [top](1_matching.md#9_structure/1_matching::lem::top). Add the resulting constraints to both sides by [one](#9_structure/3_alignment::lem::one). Compatibility follows from the composition rule on both sides. Keep the original links and all accumulated constraints. Every solution projects into each intersection, and the new sides are subsets of the old ones.

2. **Rejection and restriction.** Reject on an empty side. If an actual projection differed, at least one nonempty side has become a strict subcoset, so its order has at least halved. The sum of log orders bounds the number of strict rounds. When all projections agree, right translate by the inverse of a representative of the first side. The second translated coset has an element $z_1$ of trivial top because the top projections agree.

   To see strictness, choose a top or row value in one actual projection and absent from its counterpart. It came from some full assignment on that side. This assignment now fails an imposed constraint, even if it would have passed every other row. Thus the new nonempty coset is properly contained in the old one, and their subgroup orders differ by an index at least two.

3. **Common possibilities.** Write $C_O^A,C_O^B$ for the two top-kernel images on $O$. At top identity the common projection gives

   $$
                        C_O^A=C_O^B x_O(z_1).
   $$

   Taking differences gives $C_O^A=C_O^B=:C_O$. Taking the identity in $C_O^B$ then gives $x_O(z_1)\in C_O$. At fixed $q$ any two possible maps differ by the action of $C_O$ on the source. Since a lift conjugates the source kernel to the target kernel on rows, these maps all take each orbit to the same target orbit. This conclusion allows several position orbits in a single row. $\blacksquare$
