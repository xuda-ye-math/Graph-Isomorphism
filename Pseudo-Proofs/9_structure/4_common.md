---
namespace: 9_structure/4_common
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/4_mass.md
  - ../2_groups/5_compact.md
  - ../8_height/1_prices.md
  - ../8_height/2_linear.md
  - ../8_height/3_closure.md
  - 1_matching.md
  - 2_layers.md
  - 3_alignment.md
---

# Common projections and the second intersection

Distinguish the orbits whose induced support action has lost too little potential. This distinction propagates along links on either side. A final intersection removes the independent support groups, and compatibility of the links recovers the simultaneous pure diagonals.

## A distinguished orbit and its transfer

<a id="9_structure/4_common::def::distinguished"></a>`def::distinguished` << [9_structure/3_alignment::def::setting](3_alignment.md#9_structure/3_alignment::def::setting), [9_structure/3_alignment::def::common](3_alignment.md#9_structure/3_alignment::def::common), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential), [8_height/1_prices::def::price](../8_height/1_prices.md#8_height/1_prices::def::price)

**Definition (Distinguished orbit).**
Work after [align](3_alignment.md#9_structure/3_alignment::prop::align). For each orbit $D$ of $C_O$ on $O$ test case 3 of [alternative](3_alignment.md#9_structure/3_alignment::lem::alternative) at threshold $\lambda$. In this case denote the maximal supports by $X_u^*$, their size by $s$, the product by $Y$, and the conjugation image on $Y$ by $M_Y$. Distinguish $D$ exactly when this case holds, $A_s$ is type II and
$$
                        \varphi(M_Y)\ge\Phi-\epsilon_1 .
$$
The test is intrinsic under row transport, by maximality of the supports and the common choice of $\Phi$.

---

<a id="9_structure/4_common::lem::drop"></a>`lem::drop` << [def::distinguished](#9_structure/4_common::def::distinguished), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential)

**Lemma (All remaining orbits lose potential).**
If $D$ is not distinguished and $C_D\ne1$, then $\varphi(C_D)\le\Phi-\epsilon_1/2$. On a distinguished orbit the quotient $C_D/Y$ has height at most $j_i-1$ for the parent $i$.

**Proof.**

1. **Preliminary bounds.** The last assertion is part 3 of [alternative](3_alignment.md#9_structure/3_alignment::lem::alternative). For the first assertion apply that lemma at the stricter threshold $\lambda_2$. Its first two cases give the claimed drop since $\tau(C_D)\le\tau(P_i)$ and $\delta>\epsilon_1/2$. In the third case the same maximal supports would occur at threshold $\lambda$. Write $\Gamma$ for the position action on $D$. By [rows](2_layers.md#9_structure/2_layers::lem::rows) we have $h(\Gamma)\le j_i-\varpi(A_t)$.

   The use of two thresholds separates a geometric test from a numerical estimate. A support at the stricter threshold is also large at the weaker threshold. Both tests then give the same set, because the maximal support at the weaker threshold contains the stricter one and hence itself meets the stricter threshold. The quotient and conjugation image are consequently the same. The price comparison below may use the smaller error $1-\lambda_2$.

2. **Type I.** If $A_s$ is type I, use the extension estimate of [height](../8_height/3_closure.md#8_height/3_closure::thm::height) for the inner group, one sign layer and $\Gamma$. By [crossing](../8_height/1_prices.md#8_height/1_prices::lem::crossing),

   $$
                 h(M_Y)\le \varpi(A_s)+1+h(\Gamma)\le j_i-1 .
   $$

   Since $C_D$ embeds in $M_Y\times C_D/Y$, both components give the height drop.

3. **Type II.** If $A_s$ is type II the distinguishing test must fail in potential. When $h(C_D)\le h(C_D/Y)$ use the height drop again. In the remaining case use the mass bound at the stricter threshold to obtain

   $$
    \begin{aligned}
    \varphi(C_D)&\le \varphi(M_Y)+\log(1+2(1-\lambda_2))\\
                 &<\Phi-\epsilon_1+\log(1+2^{-19})<\Phi-\epsilon_1/2 .
    \end{aligned}
   $$

   Here $(1+2^{-19})^2<1+2^{-13}$. $\blacksquare$

---

<a id="9_structure/4_common::lem::size"></a>`lem::size` << [def::distinguished](#9_structure/4_common::def::distinguished), [8_height/1_prices::def::height_data](../8_height/1_prices.md#8_height/1_prices::def::height_data), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential)

**Lemma (Uniqueness and a pure lift).**
For a distinguished orbit $D$ one has
$$
    \varpi(A_s)=\varpi(A_t),\qquad
    \frac{|O|\tau(A_t)}{|D|(\tau(A_s)+11)}\le 1+2^{-13},
    \qquad |D|>(1-2^{-11})|O|.
$$
Consequently a row has at most one distinguished orbit. Its $Y$ occurs inside $C_O$ acting trivially on all letters outside its supports.

**Proof.**

1. **Height estimate.** Let $\Gamma$ be the permutation image on $D$. The subgroup $Y$ witnesses the following height bound on the conjugation image. Indeed $M_Y/Y$ has a sign kernel over $\Gamma$, and the type II action required by [height_data](../8_height/1_prices.md#8_height/1_prices::def::height_data) is exactly $\Gamma$. Counting the signs and the mass of the position permutation gives

   $$
    h(M_Y)\le\varpi(A_s)+h(\Gamma),\qquad
    \tau(M_Y)\le |D|(\tau(A_s)+11).
   $$

   To check the witness conditions, put $k=\varpi(A_s)+h(\Gamma)$. The position action has height precisely $k-\varpi(A_s)$. The quotient by $Y$ has height at most $1+h(\Gamma)\le k-1$ since the sign kernel is abelian and $\varpi(A_s)\ge2$ in this range. This proves the height estimate without adding a sign layer to $k$. For mass, the signs cost at most $|D|$ and the position action at most $10|D|$. Add these to $\tau(Y)$.

   At the parent we have by [rows](2_layers.md#9_structure/2_layers::lem::rows)

   $$
                    \Phi\ge \varpi(A_t)+h(\Gamma)+\log(|O|\tau(A_t)).
   $$

   Indeed the original type II witness gives $j_i\ge\varpi(A_t)+h(\Gamma)$ because $\Gamma$ is a section of its position action. Also $P_i$ has mass at least $|O|\tau(A_t)$ from the full simple product. The same parent controls both terms in $j_i+\log\tau(P_i)$.

2. **Combining the bounds.** Combining these bounds yields

   $$
    \varpi(A_t)-\varpi(A_s)+\log\frac{|O|\tau(A_t)}{|D|(\tau(A_s)+11)}
    \le\epsilon_1 .
   $$

   Monotonicity of the price gives a nonnegative integer difference. Since $t>2^{41}$ and $s>\lambda t$, both masses equal their caps and $11/\tau(A_s)<2^{-30}$. The log term is at least $-\log(1+2^{-30})$. Thus the integer difference is zero. In particular

   $$
                \frac{|O|}{|D|}\le(1+2^{-13})(1+2^{-30})<(1-2^{-11})^{-1}.
   $$

   Two disjoint orbits of this size cannot occur.

   More explicitly $0\le\varpi(A_t)-\varpi(A_s)\le\epsilon_1+\log(1+2^{-30})<1$. The integer gap therefore vanishes. Exponentiating the remaining inequality gives the ratio estimate in the statement. Multiplying it by $(\tau(A_s)+11)/\tau(A_t)\le1+2^{-30}$ gives the bound on $|O|/|D|$.

3. **Pure lift.** Here the faithful domains of [compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact) are the natural letters, since $s,t\ge7$. The image on $D$ of the kernel fixing all other positions and their letters pointwise is normal in $C_D$. Its intersection with $Y$ is all or trivial, since $C_D$ acts transitively on the simple factors of $Y$. In the latter case $Y$ embeds into the quotient by that image, which is a section of the action on the other positions. That section has insufficient mass by additivity and the symmetric-group bound of [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size), applied to the permutation of the other $|O|-|D|$ positions and to the $t$ letters at each of them, since

   $$
             (|O|-|D|)(10t-2)<|D|(10s-13)=\tau(Y).
   $$

   In detail, with $e=|O|-|D|$ the action on the other positions lies in $S_t\wr S_e$. For $e\ge1$ the estimate for $S_e$ is at most $10e$ and the estimate on each $S_t$ is at most $10(t-1)-2$. Hence the mass is at most $e(10t-2)$, also true at $e=0$.

   The orbit fraction gives $e/|D|<1/(2^{11}-1)$, while $(10s-13)/(10t-2)>1/2$. Thus the strict inequality holds. A lift of a member of $Y$ in the indicated kernel acts trivially off $D$ and already fixes its complementary letters in $D$. This proves purity in the full row. $\blacksquare$

---

<a id="9_structure/4_common::prop::propagation"></a>`prop::propagation` << [def::distinguished](#9_structure/4_common::def::distinguished), [9_structure/3_alignment::def::main](3_alignment.md#9_structure/3_alignment::def::main), [9_structure/3_alignment::def::common](3_alignment.md#9_structure/3_alignment::def::common)

**Proposition (Transfer across an original main link).**
If $O$ and $O'$ lie in one selected class of either side and $O$ has a distinguished orbit, then $O'$ has the corresponding distinguished orbit. The main identification restricts to its support letters, identifies the two products $Y,Y'$ and intertwines the conjugation images. The same assertion holds along a path of links using either side.

**Proof.**

1. **Transporting the action.** The alternating group of each support in $Y$ preserves the original main set at its position. It is transitive on its support, which is larger than the complement of that main set. Thus the support lies in the main set. In the homogeneous groups the original links still hold at top identity, by taking differences of the constrained assignments. Every value of $C_O$ or $C_{O'}$ comes from such an assignment. Therefore their projections to the old main sets are identified by the natural bijections in [links](3_alignment.md#9_structure/3_alignment::lem::links).

   The corresponding position orbit $D'$ has the same size and action $\Gamma$ as $D$. By [size](#9_structure/4_common::lem::size) the main projection at $O'$ contains the transferred product $Y'$ acting trivially on the rest of the main letters. It is minimal normal in this projection, since it was normal at the source and the position action on its factors is transitive.

   To clarify the two kinds of support, the old main sets were computed before imposing common projections. Every new top-kernel row projection is contained in the corresponding old one, so it preserves their family. A nonempty intersection of a new support with the old main set at its position is unavoidable by their sizes. The pure alternating group on that new support is transitive there and preserves the old set, so the entire support is contained in it. Hence reading the restriction to the old main set loses none of this pure group.

2. **Size at the target.** Let $t'$ be the full letter count at $O'$. Then $t'\ge s$. Compare the upper estimates for $M_Y$ in [size](#9_structure/4_common::lem::size) with the lower bound on $\Phi$ for $O',t'$ and the same $\Gamma$. This gives

   $$
    \frac{|O'|(10t'-13)}{|D'|(10s-2)}\le1+2^{-13},\qquad
    |D'|>(1-2^{-11})|O'|.
   $$

   Here monotonicity ensures that the price difference remains nonnegative. Dropping the orbit ratio gives $10t'-13\le (1+2^{-13})(10s-2)$. Since $t'>2^{41}$, this implies $s>\lambda t'$.

   Explicitly $10s\ge(10t'-13)/(1+2^{-13})+2$. The factor $1/(1+2^{-13})$ is larger than $1-2^{-13}$. The difference between this last number and $\lambda=1-2^{-10}$ is $7\cdot2^{-13}$, more than enough to absorb $13/(10t')$.

3. **Purity at the target.** Take the kernel of the joint action on the position indices and on all complementary letters outside the old main sets. Its image on the main letters is normal in the main projection. If the image did not contain $Y'$, minimality would make $Y'$ a section of the joint action just removed. That action has mass at most

   $$
                   |O'|(10(1-\lambda)t'+10)<|D'|(10s-13).
   $$

   In this bound there are at most $(1-\lambda)t'$ complementary letters in each old position, so their symmetric groups cost at most $10(1-\lambda)t'$ per position. In addition we allow $10|O'|$ for their permutation. This also covers empty complements by explicitly retaining the permutation of positions. Since $|D'|/|O'|>1-2^{-11}$ and $s>\lambda t'$, the right side exceeds this entire allowance. Thus $Y'$ occurs as pure alternating maps in $C_{O'}$. Each lift is the identity on the other main letters by its prescribed main value and on the complementary letters by the kernel condition.

4. **Maximality.** Suppose the maximal support in a projection of $R_{D'}$ were larger than the transferred one. By [maximal](../8_height/2_linear.md#8_height/2_linear::lem::maximal) it contains the transferred support. Its alternating group lies on the old main letters, by the same transitivity argument used at the source. Lift its actions through $C_{O'}$ and transport the main actions back. This gives a subgroup of $C_D$ fixing the positions of $D$ whose projection to the old main letters at the specified position contains the larger alternating group.

   Take the preimage of that simple group there. Its kernel on the complementary letters at that position still maps onto the simple group, since the symmetric group of the complement is too small to have that section. Taking the derived subgroup kills the signs at every position in $D$ and keeps the perfect simple image. Thus the projection of $R_D$ already contained that larger alternating group on the full letter set, a contradiction.

   In more detail, let $V$ be the old main set at the source position and $X^+\subseteq V$ the hypothesized larger support transferred back to it. Within the subgroup fixing the positions of $D$ take the preimage of $A_{X^+}$ on $V$. This preimage surjects onto $A_{X^+}$. Its kernel on the letters outside $V$ at that position has normal image in $A_{X^+}$. A trivial image would make $A_{X^+}$ a section of $S_{t-|V|}$, impossible since $|X^+|\ge s>\lambda t$ and $|V|>\lambda t$.

   The kernel therefore still surjects. Its derived group maps onto the perfect $A_{X^+}$ and has even permutations at all positions, since the coordinate signs form an abelian image. Its projection at the chosen position is the full $A_{X^+}$ fixing all other letters of that position. This is the contradiction to maximality in the full-letter projection of $R_D$.

   The conjugation images on $Y$ and $Y'$ agree under transfer by their identified main actions. Their type and potential test are the same. Each next link uses the same $\Phi$ and the same transferred image, proving the path assertion. $\blacksquare$

---

## Stabilizing the simultaneous constraint

<a id="9_structure/4_common::def::projection"></a>`def::projection` << [9_structure/3_alignment::def::common](3_alignment.md#9_structure/3_alignment::def::common), [def::distinguished](#9_structure/4_common::def::distinguished), [9_structure/3_alignment::def::main](3_alignment.md#9_structure/3_alignment::def::main)

**Definition (Common distinguished action).**
Take the aligned cosets $A_1,B_1z_1$ of [align](3_alignment.md#9_structure/3_alignment::prop::align). Over the top $Q_1$ allow the full row pairs of their common projections, independently at each row. This defines a group, by taking the projections of the first homogeneous side. Let $\xi$ be its joint map to the top and the conjugation action on all the distinguished products. Write
$$
                       W=\xi(A_1)\cap \xi(B_1z_1).
$$
This map exists since top lifts transport the products, and at fixed top all choices differ by actions of $C_O$ normalizing them. With no distinguished orbit we just use the top.

---

<a id="9_structure/4_common::lem::stabilize"></a>`lem::stabilize` << [def::projection](#9_structure/4_common::def::projection), [9_structure/3_alignment::def::restrictions](3_alignment.md#9_structure/3_alignment::def::restrictions), [9_structure/1_matching::def::local](1_matching.md#9_structure/1_matching::def::local)

**Lemma (Stabilization of individual projections).**
One can reject or reach a system for which $W$ is nonempty and imposing its full preimage on each side preserves that side's top and all full individual projections. This takes polynomially many table, local and available-product operations. It uses no recursive ordinary task.

**Proof.**

1. **Projected systems.** At top identity each projected system splits over its own selected classes of distinguished rows and the unlinked distinguished singletons. Independence follows from [one](3_alignment.md#9_structure/3_alignment::lem::one) and the form of the expansion. By [propagation](#9_structure/4_common::prop::propagation) a class meeting these rows consists entirely of them, and its action on one distinguished product determines all the other actions in the class. The projected part kernels therefore satisfy the injectivity in [rows](1_matching.md#9_structure/1_matching::def::rows).

   For the independence statement, fix a top and one assignment on the side. Each individual constraint now concerns just one full row map at that top. On a selected class the only remaining relation between rows is that its main maps come from a common original lift. Choices on another class use separate lifts. Restricting the top or adding new individual constraints does not couple different classes when the top is fixed. This argument applies **before** retaining the simultaneous pullback of $W$.

   At a distinguished row the group induced by the permitted row stabilizer contains all the inner maps of $Y$ by [size](#9_structure/4_common::lem::size) and acts transitively on $D$ via $C_D$. It is a section of the corresponding row stabilizer and has $|D|\le |O|\le M_0$ positions. Hence it is a local group with the required parameter bound. Apply [diagonal](1_matching.md#9_structure/1_matching::thm::diagonal) to compute $W$. An empty answer rejects.

2. **Pullback.** Pull $W$ back in each side by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). If the top or any individual projection shrinks, retain only the new individual and top constraints at this round. Keep all earlier individual constraints and the original links. Undo the common right translation when expressing the new constraints in the original coordinates. Reapply [align](3_alignment.md#9_structure/3_alignment::prop::align), compute the distinguished orbits afresh and repeat. Every genuine solution survives. The side with a strict projection loss becomes a strict subcoset even after discarding the simultaneous conditions. The sum of the two log orders bounds the number of restarts.

   In particular a discarded simultaneous condition must not be used later to assert independence. At a restart record only the top image and the individual row images of its pullback. Recompute each side from its expansion, the original links and the accumulated individual tests. The resulting coset is contained in the preceding one, because the earlier tests are retained. An actual value just removed at one projection cannot reappear under these new tests, so strict loss still bounds the number of restarts.

3. **No loss.** In the final round write $W_0=\xi(A_1)\cap\xi(B_1 z_1)$ for the nonempty coset before translation. Choose $a\in A_1$ and $b\in B_1 z_1$ with the **same** image $w\in W_0$. These are lifts of one common value. They are not required to agree on full rows. Set

   $$
       W=W_0 w^{-1}=\xi(A_1)\cap\xi(B_1),
       \qquad z'=b a^{-1}.
   $$

   Then $W$ is a subgroup and $\xi(z')=1$, so $z'$ also has trivial top. After right translation by $a^{-1}$ the two full preimages are

   $$
       A' = A_1\cap \xi^{-1}(W),\qquad
       B' z'=(B_1\cap \xi^{-1}(W))z'.
   $$

   These subgroups are obtained by pullback of a subgroup already contained in each image. The no-loss test says that the preimages had the same top and individual projections as their respective sides before translation. Taking differences cancels the common right translate. In particular the top kernels of $A'$ and $B'$ still project onto the original $C_O$ at each row. $\blacksquare$

---

<a id="9_structure/4_common::lem::pure"></a>`lem::pure` << [def::projection](#9_structure/4_common::def::projection), [def::distinguished](#9_structure/4_common::def::distinguished)

**Lemma (Simultaneous pure diagonals).**
In the stable system of [stabilize](#9_structure/4_common::lem::stabilize) denote the translated sides by $A'$ and $B'z'$ as in its proof, so $W=\xi(A')=\xi(B')$ and $\xi(z')=1$. Join the distinguished rows by all selected links on either side. Let $N_*$ be the product of their individual pure $Y$ groups. There is a subgroup $Y_*\le N_*$ consisting of one independent diagonal copy per connected component, with
$$
                        W\cap\xi(N_*)=\xi(Y_*).
$$
The group $Y_*$ lies in both source subgroups of the preimages of $W$ on full rows.

**Proof.**

1. **Projected choices.** At top identity each row still projects onto $C_O$ on each side. Thus for every $y\in Y$ at one row the inner action of $y$ occurs there in $W$, by [size](#9_structure/4_common::lem::size). Along any link, [propagation](#9_structure/4_common::prop::propagation) forces the action at the next row to be the corresponding inner map under the natural identification. Existence for every $y$ proves consistency around every cycle. The action on one row determines all actions in that component.

   For example, let $y$ act purely in row $O$. The no-loss condition supplies a lift in $A'$ at top identity with that prescribed row value. Its image lies in $W$, and since $W=\xi(B')$ the same **projected** value also has a lift on the second side. One may therefore propagate the inner action through a link of either side at each step. Along a closed path the propagated action equals its starting value, because it is read from a single element of $W$. Injectivity of the inner action of a centerless product gives the same equality for the group element.

   After translation the top-identity subgroup of $W$ is the intersection of the two projected top kernels. Each projected kernel before imposing $W$ is a product over its own parts, each part contained in one connected component. Thus setting all other components to identity preserves membership in both. This proves independence and the displayed equality, since inner action on $Y$ is faithful.

   More formally, before the final pullback the two images at top identity are products over their respective parts. A connected component of the combined links is a union of whole parts of each partition. Setting every other component to identity therefore preserves membership in each product and hence in their intersection. It is this intersection that gives the group at top identity in $W$. Within a component any one value determines all other values, and all inner values at a starting row occur. This gives exactly one independent diagonal copy per component.

2. **Full rows.** Use the pure permutations on the indicated support letters and fix all other letters. At top identity each is permitted in the individual projections by [size](#9_structure/4_common::lem::size). Every original main link holds on its entire original main set. On the support letters this follows from the transfer, and the identifications carry the remaining main letters to remaining main letters, on which the maps are identities. Put identity on the other rows.

   These maps therefore satisfy the homogeneous expanded conditions and all individual constraints on both sides before the last pullback. The resulting value belongs to $W$, giving the lifting assertion. $\blacksquare$

---

## The second-stage children

<a id="9_structure/4_common::thm::second"></a>`thm::second` << [def::projection](#9_structure/4_common::def::projection), [9_structure/1_matching::def::ordinary](1_matching.md#9_structure/1_matching::def::ordinary), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential), [9_structure/2_layers::def::schedule](2_layers.md#9_structure/2_layers::def::schedule), [9_structure/3_alignment::def::setting](3_alignment.md#9_structure/3_alignment::def::setting)

**Theorem (Second-stage nonabelian intersection).**
The alternating intersection of [setting](3_alignment.md#9_structure/3_alignment::def::setting) uses at most three ordinary projected children. Every nontrivial kernel factor in those children is a section of a participating parent and has potential at most $\Phi-\Delta_0$. Each child's mass is at most four times the sum of the participating parent masses, counting paired copies separately. Apart from these children the procedure uses table, top and local operations and elementary group computations.

**Proof.**

1. **Last child.** After [stabilize](#9_structure/4_common::lem::stabilize) enlarge the ambient group using simultaneous top lifts from the first side and independent copies of the $C_D$ on the positions of each orbit $D$. An element of the top determines the images of all these orbits by [align](3_alignment.md#9_structure/3_alignment::prop::align). By conjugating the kernels under top lifts, these generators give a group whose top kernel is the independent product. Both current cosets lie in this group. The subgroup $N_*$ of [pure](#9_structure/4_common::lem::pure) is normal there, by the intrinsic definition of the supports.

   Take a single ordinary intersection in the quotient by $N_*$. The enlarged group may allow more maps on different orbits of the same row than the full row group allowed. We use $\xi$ only on the original row group, which contains both preimages and $N_*$. Let $a\in A'$ and $b\in B'z'$ have equal quotient. Then $ab^{-1}\in N_*$ and

   $$
            \xi(ab^{-1})=\xi(a)\xi(b)^{-1}
                         \in W\cap\xi(N_*)=\xi(Y_*).
   $$

   The map $\xi$ is faithful on $N_*$ because each product of support groups is centerless. By [pure](#9_structure/4_common::lem::pure) this gives $ab^{-1}\in Y_*\le A'\cap B'$. In particular $a=(ab^{-1})b\in B'z'$. Conversely a common element clearly has matching quotient. Pulling the quotient answer back inside $A'$ therefore gives the entire required intersection. Translate back through all alignments.

   On a distinguished orbit the quotient uses $C_D/Y$, and elsewhere it uses $C_D$. Their potential drops follow from [drop](#9_structure/4_common::lem::drop) and section monotonicity, since $\epsilon_1/2>\Delta_0$. Cover the local parts by their original letter sets, using the quotient denominator for each removed product. A lift fixing such a part pointwise at trivial top has trivial image on it. By the position and sign bounds of [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size), the sum of the masses is at most

   $$
                 \sum_O |O|(\tau(A_t)+11)
                       \le 4\sum_O |O|\tau(A_t).
   $$

   The participating rows are disjoint within their respective parent products.

2. **Restorations.** Use the two restorations of [expand](3_alignment.md#9_structure/3_alignment::prop::expand), one per side. The remaining two children meet the bounds there since $\delta/2>\Delta_0$. The discarded simultaneous restrictions at earlier rounds never removed a genuine solution, so no other restoration is required.

3. **Computability.** Use [compute](../8_height/3_closure.md#8_height/3_closure::thm::compute) for heights. Find all maximal supports by testing three-cycles as in [maximal](../8_height/2_linear.md#8_height/2_linear::lem::maximal), with no subset enumeration. For a positive mass write $\tau=\log m$ with integer $m\ge2$ by the caps in [mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass). The threshold tests compare $2^h\log m$ against a fixed rational multiple of $2^{h'}\log m'$. Cancel the smaller power of two. If the remaining power exceeds the larger bit length times the numerator and denominator, its side is larger. Otherwise compare integer powers of polynomial bit length after clearing denominators. All decisions are exact. $\blacksquare$

---

## Children of one ordinary task

<a id="9_structure/4_common::lem::children"></a>`lem::children` << [9_structure/1_matching::def::ordinary](1_matching.md#9_structure/1_matching::def::ordinary), [9_structure/2_layers::def::potential](2_layers.md#9_structure/2_layers::def::potential), [9_structure/2_layers::def::schedule](2_layers.md#9_structure/2_layers::def::schedule)

**Lemma (Ordinary children and abelian charge).**
For one task of mass $m=m_{\rm C}$, the upper and projected ordinary children have total mass at most $57m$. Their nontrivial kernel factors are sections of individual parent factors and each loses at least $\Delta_0$ in potential relative to $\Phi$. The sum of log orders of the abelian discrepancies left to compare is at most $4m$.

**Proof.**

The first stage has input multiplicity one. By [layer](2_layers.md#9_structure/2_layers::prop::layer) its two upper calls carry one and two copies, so the total multiplicity entering the second stage is at most three. Skipping a stage can only decrease these bounds. The final upper calls therefore contain at most $(1+2)^2=9$ copies in total, counted even if a search could have stopped earlier. Each copy uses the quotient by the original characteristic witness and loses at least one in potential.

The stage inputs have combined multiplicity at most $1+3=4$. Per input there are at most three projected children, each of mass at most four times the participating mass by [first](2_layers.md#9_structure/2_layers::prop::first) and [second](#9_structure/4_common::thm::second). These results also give the section and potential assertions. Thus the two contributions are bounded by
$$
                    9m+4\cdot3\cdot4m=57m .
$$
Finally the logarithmic order of an abelian layer is its mass. By additivity in [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size) it is at most the mass of the participating factors, giving at most $4m$ over the stage inputs. $\blacksquare$
