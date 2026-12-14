---
namespace: 8_structure/2_layers
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../1_groups/3_services.md
  - ../1_groups/4_mass.md
  - ../7_height/1_prices.md
  - ../7_height/2_linear.md
  - ../7_height/3_closure.md
  - 1_matching.md
---

# Structural layers and the first projected intersection

The characteristic witnesses are removed in two stages. Correlations from the original cosets must survive the introduction of independent local copies. We restore them by intersections in smaller quotients, including a second upper intersection on pairs.

## Potential and order of the two stages

<a id="8_structure/2_layers::def::potential"></a>`def::potential` << [7_height/1_prices::def::height_data](../7_height/1_prices.md#7_height/1_prices::def::height_data), [1_groups/4_mass::def::mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass), [7_height/3_closure::def::residual](../7_height/3_closure.md#7_height/3_closure::def::residual), [8_structure/1_matching::def::ordinary](1_matching.md#8_structure/1_matching::def::ordinary)

**Definition (Ordinary potential).**
For a nontrivial group $X$ write $\varphi(X)=h(X)+\log\tau(X)$. Treat the trivial group as absent from maxima. At a task C with nontrivial kernel put
$$
 \begin{aligned}
 j_i&=h(P_i),\qquad F_i=D_{j_i-1}(P_i),\\
 \Phi&=\max_i\varphi(P_i),\qquad m_{\rm C}=\sum_i\tau(P_i).
 \end{aligned}
$$
Each $F_i$ is a nontrivial characteristic witness by [height](../7_height/3_closure.md#7_height/3_closure::thm::height) and minimality of $j_i$. In particular $h(P_i/F_i)\le j_i-1$. Compute the witnesses by [compute](../7_height/3_closure.md#7_height/3_closure::thm::compute). Section monotonicity applies to both components of $\varphi$. Set
$$
          \delta=1/32,\qquad \epsilon_1=\log(1+2^{-13}),\qquad
          \Delta_0=2^{-15}.
$$

---

<a id="8_structure/2_layers::def::schedule"></a>`def::schedule` << [def::potential](#8_structure/2_layers::def::potential), [7_height/1_prices::def::price](../7_height/1_prices.md#7_height/1_prices::def::price)

**Definition (Two-stage schedule).**
Write $\prod_i F_i=F_a\times F_b\times F_{\rm ab}$, with $F_b$ the product of alternating type II factors, $F_a$ the remaining nonabelian factors, and $F_{\rm ab}$ abelian. All three are normal in $H$ by the characteristic choices and transport of coordinates.

- First process $F=F_a$ when it is nontrivial. Use two upper intersections as described by the layer operation below. Each of these upper intersections is solved by processing the remaining $F_b\times F_{\rm ab}$ or its corresponding copies.
- In that second stage use the images of the original remaining layers. If $F_a=1$, begin directly with the second stage. Upper calls out of this stage become new ordinary tasks C. When a stage has a trivial layer it is skipped.
- Projected intersection calls arising from the nonabelian image of either stage are separate ordinary children. The abelian procedure acts only on the remaining abelian discrepancy.

There is no new height choice between the stages. The notation $j_i,P_i,F_i,\Phi$ for the bounds always refers to the original parent. A second-stage kernel factor may already be a quotient by its first-stage layer and can be repeated in the paired quotient. The first layer centralizes the remaining layers, so it does not change their conjugation actions.

For example, a nontrivial $F_a$ gives a first upper computation on $H/F_a$ and can give a second one on pairs with the same top. The first uses one copy of each remaining layer in that quotient. The paired computation uses two. Both computations handle the remaining layer using its original witness data. Thus a two-stage path can end with at most four copies of a given original factor in one upper child. Distinct upper children are counted separately.

---

## The two upper intersections

<a id="8_structure/2_layers::def::aligned"></a>`def::aligned` << [def::schedule](#8_structure/2_layers::def::schedule), [8_structure/1_matching::def::ordinary](1_matching.md#8_structure/1_matching::def::ordinary)

**Definition (Aligned data).**
In a current stage write $F=F_{\rm na}\times F_{\rm ab}$ for its nonabelian and abelian parts, either possibly trivial. Use $H$ and $S_H$ for the group and its top kernel at this stage. The first upper intersection is the intersection of the two projected cosets in $H/F$. An empty answer settles the problem. Otherwise restrict to the common projected coset and lift one of its elements separately. Right translate both inputs by the inverse of its first lift. By [pair](1_matching.md#8_structure/1_matching::lem::pair) this leaves
$$
               A\cap Bu,\qquad u\in F,\qquad
               AF/F=BF/F=\bar D\le H/F .
$$
Let $Q_0\le Q_H$ be the top image of $\bar D$, let $\bar\Gamma$ be its kernel over $Q_0$, let $D$ be its preimage in $H$, and set $S_0=D\cap S_H$. Both $A$ and $B$ project onto $Q_0$, and $S_0$ contains $F$.

To check the normalization, let the common upper answer be $\bar D\bar c$. Choose lifts $a,b$ of $\bar c$ in the two given cosets. The inverse images of the common answer inside those cosets are $A a$ and $B b$, where $A,B$ are the respective source subgroups restricted to the inverse image of $\bar D$. They still map onto $\bar D$. Multiplying both cosets by $a^{-1}$ gives $A$ and $B u$ with $u=b a^{-1}\in F$. After solving the aligned problem restore $a$ on the right.

---

<a id="8_structure/2_layers::lem::rows"></a>`lem::rows` << [def::aligned](#8_structure/2_layers::def::aligned), [def::potential](#8_structure/2_layers::def::potential), [8_structure/1_matching::def::local](1_matching.md#8_structure/1_matching::def::local)

**Lemma (Rows of simple factors).**
Suppose $F_{\rm na}\ne1$. Take the $\bar\Gamma$-orbits $O$ of its simple direct factors inside each original kernel factor. These are also the orbits of $S_0$. They are permuted by $D$ through $Q_0$. For $F_O=T^O$ let $P_O$ be the conjugation image of $S_0$ on $F_O$. Then for a parent $i$,
$$
 \begin{gathered}
    F_O\cong\operatorname{Inn}(F_O)\le P_O\le\operatorname{Aut}(T)\wr S_O,
       \qquad P_O\text{ is a section of }P_i,\\
    |O|\tau(T)\le\tau(P_O)\le4|O|\tau(T),\qquad
    \tau(P_O)\le\tau(P_i),\qquad |O|\le \log |P_i|\le M_0 .
 \end{gathered}
$$
The group $F_O$ is the unique minimal normal subgroup of $P_O$. The height of $P_O/F_O$ is at most $j_i-1$. For type I this quotient has height at most $j_i-\omega(T)$, and for type II this last bound holds on the position action on $O$.

**Proof.**

1. **Position action.** The action of $F$ is inner and so fixes every position. Normality of $S_0$ in $D$ gives the transported orbits. On the indicated coordinates $S_0$ acts through the projection to the original kernel factor or its quotient. The presence of $F_O$ and transitivity imply minimal normality of its inner copy by the normal subgroup description in [sections](../7_height/3_closure.md#7_height/3_closure::lem::sections). A normal subgroup meeting the inner product trivially would centralize it. An automorphism commuting with all inner automorphisms of a centerless group fixes every group element. This proves uniqueness.

2. **Size and height.** The lower mass bound comes from the subgroup $F_O$. The upper bound comes from the wreath estimate of [size](../1_groups/4_mass.md#1_groups/4_mass::lem::size). The product of $|O|$ simple groups has log order at least $|O|$, and all these groups occur in $P_i$. This gives the slot bound. For the quotient by inner automorphisms, the $i$-coordinate of $S_0$ acts on the factors in $O$ and each element of $F_i$ acts there by inner automorphisms. It follows that the induced outer action is a section of $P_i/F_i$.

   For a type I group restrict the action specified in [height_data](../7_height/1_prices.md#7_height/1_prices::def::height_data) to the stabilizer of $O$ and then to those positions. Its image has height at most $j_i-\omega(T)$ by [height](../7_height/3_closure.md#7_height/3_closure::thm::height). The kernel of the action of $P_O$ modulo inner maps is exactly $F_O$. For type II the same procedure only gives that stronger estimate on the permutation of the positions. The first-stage quotient does not change these actions, since the part already divided out centralizes all remaining factors. $\blacksquare$

---

<a id="8_structure/2_layers::lem::projection"></a>`lem::projection` << [def::aligned](#8_structure/2_layers::def::aligned), [8_structure/1_matching::def::local](1_matching.md#8_structure/1_matching::def::local)

**Lemma (Independent ambient rows).**
In a stage with nontrivial $F_{\rm na}$ take the joint map
$$
                \rho:D\longrightarrow Q_0\times\operatorname{Aut}(F_{\rm na})
$$
given by the top and conjugation. Adjoining the $P_O$ independently to $\rho(D)$ gives a group with kernel $\prod_O P_O$ over $Q_0$. Retain $\rho(A)$ and $\rho(Bu)$ as the two original images. Write $A_O$ and $B_O$ for the projections at $O$ of the respective homogeneous top kernels. Then
$$
                       A_OF_O=B_OF_O=P_O.
$$
The stabilizer of a row in the enlarged group induces a local group on its simple positions.

**Proof.**

1. **Fibers.** A row fiber is the disjoint union of the domains $\Delta(T)$ of its simple factors. Conjugation determines bijections of these fibers. Use actual transporters to identify fibers in an orbit. The corresponding automorphism actions are faithful. The independent product is normalized by $\rho(D)$, and the latter's top kernel is contained in the product by construction. This proves the kernel assertion. Also $S_0=(A\cap S_H)F=(B\cap S_H)F$. Taking the conjugation images at one row gives the displayed equalities.

   Indeed, given $s\in S_0$, choose $a\in A$ with $aF=sF$ by the common upper image. Then $a$ has trivial top and $s\in(A\cap S_H)F$. The other inclusion follows from $A\le D$ and $F\le S_0$. The proof for $B$ is identical. Adjoining independent $P_O$ changes only the ambient group in which we perform comparisons. The two cosets still use their original correlated projections.

2. **Stabilizer.** At a fixed row the stabilizer image contains $P_O$, normal there. Hence it contains all inner automorphisms and is transitive on positions. The quotient above $P_O$ comes from a subgroup of $Q_0$, so the entire local group belongs to $\widehat\Gamma_d$ by [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section). The slot bound is [rows](#8_structure/2_layers::lem::rows). The concrete actions and factor identifications can be computed by [compute](../7_height/3_closure.md#7_height/3_closure::thm::compute) and the factor actions of [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). $\blacksquare$

---

<a id="8_structure/2_layers::prop::layer"></a>`prop::layer` << [def::aligned](#8_structure/2_layers::def::aligned), [def::schedule](#8_structure/2_layers::def::schedule), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Proposition (The paired upper intersection).**
Given the intersection of the projected cosets of [projection](#8_structure/2_layers::lem::projection), a single further upper intersection suffices to compute the coset of all pairs in $A\times Bu$ agreeing modulo $F_{\rm ab}$. For $F_{\rm na}=1$ the first upper intersection already gives the required pairs. With $F_{\rm ab}=1$ projection of the paired answer gives the desired intersection in the current group.

**Proof.**

1. **Upper action.** For $F_{\rm na}=1$ use [pair](1_matching.md#8_structure/1_matching::lem::pair) directly on the first upper answer. Otherwise use the same lemma to lift all pairs agreeing under $\rho$. Their projected coset in $(H/F)^2$ lies in the group

   $$
          \{(x,y)\in(H/F)^2:\pi(x)=\pi(y)\},
   $$

   where $\pi$ is the top projection. This group has the same top $Q_H$ and exactly two independent copies of every current kernel factor modulo its portion of $F$. Intersect the projected coset with the diagonal in this group using the second upper call. Pull back inside the already constrained paired coset. The kernel and membership requirements of this pullback are those of [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets).

   For clarity, the kernel over the top in $H/F$ is $\prod_i P_i^{\rm cur}/(P_i^{\rm cur}\cap F)$, where $P_i^{\rm cur}$ denotes the copy of the current kernel factor. In the paired group either entry at top identity can be chosen independently, giving two copies of this product. Generate the paired group by the two kernels and simultaneous lifts of the top generators. The product cover uses separate local parts for each copy, so pointwise fixation of the corresponding part by a trivial-top lift still forces a trivial coordinate.

   The first upper intersection tells us **which** projected values are common. Lifting all pairs that agree under $\rho$ need not pair equal projected values. The diagonal in the paired upper group imposes this remaining equality on the very same pair, preserving the constraint already imposed under $\rho$.

2. **Remaining difference.** The two elements now differ by an element of

   $$
                       F\cap C_H(F_{\rm na})=F_{\rm ab}.
   $$

   The equality holds since $F_{\rm na}$ has trivial center and commutes with $F_{\rm ab}$. Conversely a pair agreeing modulo $F_{\rm ab}$ agrees in both projections. Thus no solution has been lost and every surviving pair has precisely the required property. Equal pairs project to the answer when the abelian discrepancy is trivial, with the initial translation undone.

3. **Schedule.** Under the schedule, the final upper groups have only copies of local quotients $P_i/F_i$. Each nontrivial one has potential at most $\Phi-1$ by [potential](#8_structure/2_layers::def::potential) and monotonicity of the mass. This statement concerns the final upper children. The two other types of work, the projected intersections and abelian discrepancies, have been kept separate. $\blacksquare$

---

## First-stage rows

<a id="8_structure/2_layers::lem::proper"></a>`lem::proper` << [def::potential](#8_structure/2_layers::def::potential), [def::aligned](#8_structure/2_layers::def::aligned), [7_height/1_prices::def::price](../7_height/1_prices.md#7_height/1_prices::def::price)

**Lemma (Proper row at the first stage).**
For a row $O$ of simple type $T$ in the first stage, if $1<A_O<P_O$ then $\varphi(A_O)\le \Phi-\delta$. The same holds on the second side.

**Proof.**

1. **Projection cases.** The first stage processes $F_a$, so by [schedule](#8_structure/2_layers::def::schedule) the type $T$ is type I or nonalternating type II. By [projection](#8_structure/2_layers::lem::projection), $A_OF_O=P_O$ and $A_O$ permutes the positions in $O$ transitively. Write $R=A_O\cap F_O$. Since $R$ is normal in $A_O$, its simple-coordinate projections are either all proper or all full.

2. **Proper projections.** If all are proper and $T$ is type I then $h(R)\le\tau_0(T)-1$ by the integral mass bound on the proper projections, product and subgroup closure<sup>[height](../7_height/3_closure.md#7_height/3_closure::thm::height)</sup>. The quotient $A_O/R$ is isomorphic to $P_O/F_O$, of height at most $j_i-\omega(T)$ by [rows](#8_structure/2_layers::lem::rows). This gives $h(A_O)\le j_i-1$.

   For nonalternating type II use the kernel of the position action. Modulo $R$ it embeds in $\operatorname{Out}(T)^O$, a solvable group by [outer](../1_groups/2_sections.md#1_groups/2_sections::lem::outer). No projection of the position kernel to $\operatorname{Aut}(T)$ can contain $T$, since a perfect subgroup there would be contained in the corresponding projection of $R$. By [proper_nonalt](../7_height/2_linear.md#7_height/2_linear::lem::proper_nonalt) this kernel has height at most $\omega(T)-1$. The position image has height at most $j_i-\omega(T)$, again giving $h(A_O)\le j_i-1$. In both cases $\tau(A_O)\le\tau(P_i)$, so the potential drops by at least one.

   To check the perfect-image step, write $K$ for the kernel of the position action in $A_O$ and $\pi_u$ for any one coordinate map on $K$. The quotient $\pi_u(K)/\pi_u(R)$ is an image of $K/R$, hence solvable. If $\pi_u(K)$ contained $T$, its image in this solvable quotient would be perfect and therefore trivial. Then $T\le\pi_u(R)$, contradicting properness. Thus the strict height estimate applies to every coordinate of $K$, and $K$ embeds in their product.

3. **Full projections.** If all projections are full, $R$ is a product of diagonals by [diagonals](../1_groups/2_sections.md#1_groups/2_sections::lem::diagonals). These have a common width by transitivity. Width one would give $R=F_O$ and $A_O=P_O$. Thus

   $$
             \tau(A_O)\le\tau(P_O)-|O|\tau(T)/2\le(7/8)\tau(P_O)
   $$

   In detail, $A_O/R\simeq P_O/F_O$. Subtracting the masses in these two exact sequences gives $\tau(P_O)-\tau(A_O)=\tau(F_O)-\tau(R)$. A diagonal of width at least two contributes at most half the mass of its original coordinates. Hence the saving is at least $|O|\tau(T)/2$, which is at least $\tau(P_O)/8$ by the upper bound in [rows](#8_structure/2_layers::lem::rows).

   by [rows](#8_structure/2_layers::lem::rows). Height cannot increase under sections, and $\log(8/7)>\delta$. Interchanging the two sides proves the other assertion. $\blacksquare$

---

<a id="8_structure/2_layers::lem::minimal"></a>`lem::minimal`

**Lemma (An independent diagonal over a minimal kernel).**
Let $K$ be a subgroup of a product with projections onto the displayed coordinate groups, and denote the projection kernels by $N_i$. Group the coordinates with equal kernels. Suppose $N_i$ is minimal by inclusion and its image group $P_i$ has a unique minimal normal subgroup $F_i$ which is perfect. Then $K$ contains an independent copy of $F_i$ on the entire equal-kernel class, identified diagonally by the quotient isomorphisms and trivial on every other coordinate.

**Proof.**

1. **Projection kernels.** For one representative $j$ of each other class, the image of $N_j$ in $P_i$ is a nontrivial normal subgroup by minimality and inequality of kernels. Thus it contains $F_i$. Each intersection of two such kernels has image containing $F_i$, since their commutator maps onto a subgroup containing $[F_i,F_i]=F_i$. Iterate, taking $K$ itself for the empty intersection.

2. **Independent diagonal.** Let $N$ be the intersection just constructed. It kills all coordinates outside the chosen class. For any member $k$ of that class the rule $\pi_i(g)\mapsto\pi_k(g)$ is a well-defined isomorphism because the two projections have equal kernels. Thus $\pi_i$ is injective on $N$, since a trivial $i$-value there forces every coordinate to be trivial. Its image contains $F_i$. Take the inverse image of $F_i$ in $N$. This subgroup is a copy of $F_i$, supported on the selected class and identified diagonally by these isomorphisms. $\blacksquare$

---

## Restoring the original cosets

<a id="8_structure/2_layers::def::selected"></a>`def::selected` << [def::aligned](#8_structure/2_layers::def::aligned)

**Definition (Selected first-stage parts).**
Write $K_A$ for the top kernel of $\rho(A)$. Group rows by equality of the projection kernels of $K_A\to A_O$. Select a whole class when the kernel is minimal by inclusion and every member has $A_O=P_O$. Keep all other rows as singletons. Write $\widehat K_A$ for the product of the respective projections on these parts and $\widehat A=\widehat K_A\rho(A)$. Make the corresponding choices for $B$.

The partition is invariant under the top. Indeed conjugation transports the kernels and the condition of being the full row group. The product is normalized by $\rho(A)$ and contains its top kernel, so is precisely the enlarged top kernel.

---

<a id="8_structure/2_layers::prop::first"></a>`prop::first` << [def::selected](#8_structure/2_layers::def::selected), [def::potential](#8_structure/2_layers::def::potential), [def::schedule](#8_structure/2_layers::def::schedule), [8_structure/1_matching::def::ordinary](1_matching.md#8_structure/1_matching::def::ordinary)

**Proposition (Two projected children).**
The first-stage projected intersection $\rho(A)\cap\rho(Bu)$ reduces to the independent linked-parts algorithm and at most two ordinary C children with top $Q_0$. Each nontrivial child kernel factor is a section of an original kernel factor and has potential at most $\Phi-\delta$. Each projected child's mass is at most four times the sum of the parent masses of the participating copies.

**Proof.**

1. **Independent answer.** Each selected class has a top-kernel projection determined by any member. By [rows](#8_structure/2_layers::lem::rows) its full row group has unique minimal normal subgroup $F_O$. Apply [minimal](#8_structure/2_layers::lem::minimal) to obtain the independent diagonal copy of $F_O$ in $K_A$ on the class. Their product $Y_A$ is normal in $\widehat A$ since the enlarged kernel acts through the class projections and $\rho(A)$ transports the copies. It is contained in $\rho(A)$. Define $Y_B$ likewise.

   Compute $\widehat A\cap\widehat B\rho(u)$ by [diagonal](1_matching.md#8_structure/1_matching::thm::diagonal) in the ambient rows of [projection](#8_structure/2_layers::lem::projection). Each selected part satisfies the required injectivity and each singleton satisfies it automatically.

2. **Restoration.** In $\widehat A/Y_A$ intersect the projected answer with $\rho(A)/Y_A$ using one ordinary task. Pull back inside the answer. This imposes membership in $\rho(A)$ exactly since $Y_A\le\rho(A)$. Multiply by $\rho(u)^{-1}$ on the right, restore membership in $\rho(B)$ by the same operation in $\widehat B/Y_B$, then translate back. Each quotient has a product kernel over $Q_0$ with factors $P_O/F_O$ for selected representatives and $A_O$ or $B_O$ for other singletons.

   If $a$ is a lifted candidate whose image belongs to $\rho(A)/Y_A$, choose $a'\in\rho(A)$ of the same image. Then $a(a')^{-1}\in Y_A\le\rho(A)$, so $a\in\rho(A)$. Thus lifting the first quotient answer inside the current candidate set gives exactly the first membership condition. The right factor on the other side is removed before imposing membership in $\rho(B)$ and is restored afterwards.

3. **Child bounds.** A selected representative has a strict height drop by [rows](#8_structure/2_layers::lem::rows). For a proper singleton use [proper](#8_structure/2_layers::lem::proper). For a full singleton $A_O=P_O$ outside the selection, the projection kernel properly contains another kernel or equals the kernel of a proper projection. Thus $P_O$ is a quotient of some $A_{O'}$ with $A_{O'}<P_{O'}$ or by a nontrivial kernel. In the former case use [proper](#8_structure/2_layers::lem::proper). In the latter case with full $A_{O'}$, the kernel contains $F_{O'}$ by uniqueness of the minimal normal subgroup. Hence the quotient factors through $P_{O'}/F_{O'}$ and has the required strict drop. All source comparisons use the original maximum $\Phi$.

   More explicitly let $N_O$ be the projection kernel in $K_A$. If $N_{O'}\le N_O$ there is a natural surjection $K_A/N_{O'}\to K_A/N_O$. Its kernel is $N_O/N_{O'}$. If $N_O$ is minimal then a full row can remain outside the selected classes only if some projection with the same kernel is proper. If $N_O$ is not minimal choose a strict inclusion. Then the displayed kernel is nontrivial, so in the full-image case it contains the unique minimal normal subgroup. This comparison need not be within the same parent factor, which is why the potential uses a maximum.

   The total mass estimate follows by summing $\tau(P_O)\le4|O|\tau(T)$ from [rows](#8_structure/2_layers::lem::rows) over disjoint rows, since all of their simple factors occur in the original witnesses. On each selected part its union of old fibers can be kept as a single local part. A lift fixing it pointwise fixes the representative value, so the pointwise condition survives the quotient. $\blacksquare$
