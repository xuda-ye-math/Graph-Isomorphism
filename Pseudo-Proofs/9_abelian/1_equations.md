---
namespace: 9_abelian/1_equations
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../1_groups/3_services.md
  - ../1_groups/4_mass.md
  - ../2_algebra/1_fields.md
  - ../3_tables/2_wreath.md
  - ../6_vectors/6_affine.md
  - ../7_height/3_closure.md
  - ../8_structure/1_matching.md
  - ../8_structure/2_layers.md
---

# Elementary layers and nonprincipal equations

For a pair agreeing modulo an abelian layer, its discrepancy is a cocycle. A table solves the tests on the individual summands. A separate intersection restores the correlations among their kernel images.

## Independent affine corrections

<a id="9_abelian/1_equations::def::parts"></a>`def::parts` << [6_vectors/6_affine::def::affine_action](../6_vectors/6_affine.md#6_vectors/6_affine::def::affine_action), [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available)

**Definition (Affine summands).**
Let $D$ map onto an available top $Q_0$ with kernel $\Gamma$. Suppose $D$ acts affinely on $V=\bigoplus_\alpha V_\alpha$ over $\mathbb F_p$, and its linear maps permute the summands through $Q_0$. Use the block from $V_\alpha$ to $V_{\alpha^g}$ and the component of the translation at the target to define the component map $x_\alpha\mapsto x_\alpha^g$. These component maps compose by the affine law. Put
$$
       K_\alpha=\Gamma^{V_\alpha},\qquad
       T_{\alpha\delta}=\{g\in D:\alpha^g=\delta,\ x_\alpha^g=y_\delta\}.
$$
Here the superscript on a group means induced affine image. The vectors $x,y$ are the given source and target.

The component convention uses the translation at the **arriving** summand. If $g$ sends $\alpha$ to $\delta$ and $h$ sends $\delta$ to $\epsilon$, the composed translation there is $f(g)_\delta\bar h_{\delta\epsilon}+f(h)_\epsilon$. This is the $\epsilon$-component of $f(gh)$, since the linear maps permute the summands. Hence the triples in a table can be composed even if the affine maps do not preserve the zero vector.

---

<a id="9_abelian/1_equations::def::preliminary"></a>`def::preliminary` << [def::parts](#9_abelian/1_equations::def::parts), [8_structure/1_matching::def::ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary), [1_groups/4_mass::def::mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass), [8_structure/2_layers::def::potential](../8_structure/2_layers.md#8_structure/2_layers::def::potential)

**Definition (Preliminary task R).**
Let $D^\circ$ be the joint image on $Q_0$ and the affine action. Enlarge it to $\mathcal E$ by independent copies of the $K_\alpha$, each acting on just its own summand with trivial top. A preliminary task R intersects $D^\circ$ with the full vector transporter in $\mathcal E$. We retain the independent coordinates even though $D^\circ$ may correlate them. Only independent kernel factors with trivial action may be discarded, after imposing the top table on every summand. Even a summand with $K_\alpha=1$ may rule out some or all top values.

The input includes a positive charge $v_\alpha$ per participating coordinate, a specified supporting parent factor for its kernel image, and a cover. Write $m_{\rm R}=\sum_\alpha v_\alpha$ and let the potential be the maximum of $\varphi(K_\alpha)$ on nontrivial factors as in [potential](../8_structure/2_layers.md#8_structure/2_layers::def::potential). The charge need not bound $\tau(K_\alpha)$ separately. At trivial kernel only the top condition is needed.

---

<a id="9_abelian/1_equations::lem::copies"></a>`lem::copies` << [def::parts](#9_abelian/1_equations::def::parts), [def::preliminary](#9_abelian/1_equations::def::preliminary), [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table)

**Lemma (Independent affine copies).**
Given all entries $T_{\alpha\delta}$ as cosets, compute vector transport in $D$ by one compatible table in $Q_0$ and at most one preliminary task. In this task the kernel of $\mathcal E$ is $\prod_\alpha K_\alpha$, the kernel of $D^\circ$ projects onto every factor, and the source kernel of the other coset is a product of independent subgroups.

**Proof.**

1. **Projecting the table.** Project the entries to $Q_0$. Lifting three compatible choices separately and composing with the middle inverse proves the ternary rule, even with translations since each translation is read on the target. Use [tables](../3_tables/2_wreath.md#3_tables/2_wreath::thm::tables) with [top](../8_structure/1_matching.md#8_structure/1_matching::lem::top). An empty table answer precludes a solution.

2. **Independent copies.** The product of the independent copies is normalized by $D^\circ$ and contains its top kernel. Hence it is exactly the enlarged top kernel. At fixed top choose a common lift in $D$. Every local map possible at that top differs from the lift on its summand by a member of $K_\alpha$ on the source. Conversely every such correction is attained in a lift on that summand by definition of $K_\alpha$. The corrections may be made independently in $\mathcal E$. Thus the table answer is precisely the top projection of the enlarged transporter.

   For example, for a passing top $q$ choose $g\in D$ above it. For each $\alpha$ choose $g_\alpha\in T_{\alpha,\alpha^q}$ above $q$. Then $g_\alpha g^{-1}\in\Gamma$. Its component on $\alpha$ is the required correction **before** $g$. The product of these corrections on their separate summands, followed by the joint image of $g$, is a transporter in $\mathcal E$. The element so constructed need not come from one common lift in $D$.

3. **Lifting the answer.** For a representative and each generator times the representative, correct the common lift using members of the local answers at that top, obtained by [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps). Take differences to get homogeneous generators.

   At top identity the remaining source stabilizer is the product of independent stabilizers of $x_\alpha$ in $K_\alpha$. Compute each by restricting the source subgroup of a successful local entry to $\Gamma$ and taking its component image. Indeed any member of $K_\alpha$ fixing $x_\alpha$ lifts to an element of $\Gamma$ satisfying that source test. Conversely every such lift fixes the component. These generators give the whole enlarged transporter.

   Intersect with $D^\circ$ once and pull back to $D$. This is where we require all the corrections to be realized by a common element. Components with trivial $K_\alpha$ were included in the table, so their constraints on $q$ have already been imposed. The projections of the first kernel are the full $K_\alpha$ by construction. $\blacksquare$

---

## The pair discrepancy

<a id="9_abelian/1_equations::def::layer"></a>`def::layer` << [8_structure/2_layers::def::aligned](../8_structure/2_layers.md#8_structure/2_layers::def::aligned), [8_structure/2_layers::def::schedule](../8_structure/2_layers.md#8_structure/2_layers::def::schedule), [8_structure/1_matching::def::ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary)

**Definition (Local elementary layers).**
Consider pairs in a group $H$ agreeing modulo a normal product of abelian groups $Z_i$ inside the local factors $P_i$, transported by the top. Suppose $Z_i\le F_i\trianglelefteq P_i$ with $F_i$ centralizing $Z_i$ and the $F_i$ transported as a family. In [layer](../8_structure/2_layers.md#8_structure/2_layers::prop::layer) use the abelian parts of the witnesses as $Z_i$. This more general notation also allows a central subgroup in place of that abelian part.

Process whole top orbits of factors, then primary parts and successive powers of the prime. Keep the unprocessed factors in the denominator until their turn. The resulting normal filtration from $\prod_i Z_i$ to $1$ has elementary steps
$$
                     E/E'=\bigoplus_i M_i'
$$
over $\mathbb F_p$ for a single prime $p$ at each step. The top permutes these local summands. Each kernel element acts on $M_i'$ by its local projection modulo $F_i$. The sum of all layer dimensions times their respective $\log p$ is $\sum_i\log|Z_i|$.

For instance, for one invariant orbit on a primary part $Z_{(p)}$ in additive notation take $Z_{(p)},p Z_{(p)},p^2 Z_{(p)},\ldots,0$. Each successive quotient is killed by $p$. The other as yet unprocessed parts are present unchanged in both members of the step, so they contribute zero to its quotient. Orders of the successive quotients multiply to the order of the removed product. Taking logarithms gives the stated sum.

---

<a id="9_abelian/1_equations::prop::equation"></a>`prop::equation` << [def::layer](#9_abelian/1_equations::def::layer), [6_vectors/6_affine::def::affine_action](../6_vectors/6_affine.md#6_vectors/6_affine::def::affine_action), [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available)

**Proposition (Simple affine conditions for the pair coset).**
Given the coset of pairs agreeing modulo a product as in [layer](#9_abelian/1_equations::def::layer), equality reduces to successive equations $f(g)=v$ on simple prime-field modules $V$. Their total charge $\sum_V \dim V\log p$ is at most $\sum_i\log|Z_i|$. Each equation can be solved by additive corrections or transport in an available top, or reduces to one of the following two situations.

- A nonprincipal cocycle on a faithful simple linear image $R$ with a nontrivial normal subgroup $K$ induced by the local kernel.
- Ordinary linear transport in the first projection $D$ of the current pair group, with nontrivial local kernel image $K$ on the same simple module.

**Proof.**

1. **Cocycle.** Let $Lz$ be the current coset of pairs agreeing modulo $E$, with $z=(z_1,z_2)$. On the group of such pairs put $f(a,b)=a^{-1}b\bmod E'$. Using conjugation by the first entry as a right action on $E/E'$ gives

   $$
    f(gh)=f(g)^h+f(h),\qquad
    f(gz)=0\quad\Longleftrightarrow\quad f(g)=-f(z)^{z_1^{-1}} .
   $$

   Indeed for $g=(a,b)$ and $h=(c,d)$ the defect of $gh$ is $c^{-1}(a^{-1}b)c\,(c^{-1}d)$. Apply [simple_quotients](../6_vectors/6_affine.md#6_vectors/6_affine::lem::simple_quotients) successively with the restricted source group after each answer. Dimensions spent telescope even when the next simple quotient changes. This proves the charge bound.

   More explicitly $f(gz)=f(g)^{z_1}+f(z)$ uses the first coordinate of the chosen pair representative. The solution for $g$ belongs to the subgroup $L$. If its answer there is $L_1 r$, the new pair coset is $L_1(r z)$, whose members agree modulo $E'$. This explains both the inverse action on $f(z)$ and the order in which the representatives are restored.

2. **Linear kernel.** Retain $f,L$ for the current cocycle and group on $V$. Write $D$ for the first projection of $L$, $Q_0$ for its top and $\Gamma=D\cap S_H$. Write $R$ for the linear image on $V$ and $J$ for the linear kernel in $L$. By [translation_kernel](../6_vectors/6_affine.md#6_vectors/6_affine::lem::translation_kernel), either additive corrections solve the equation, or $f$ descends through $R$ and hence through $D$. All linear kernels here are obtained by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic).

   The linear map on $L$ depends only on its first coordinate. Thus the kernel of $L\to D$ lies in $J$. In the case $f(J)=0$ the value of $f$ is constant on fibers of $L\to R$, so it is also constant on fibers of $L\to D$. In particular, if $\Gamma$ has trivial linear image, the descended affine action on $D$ factors through its top without any hidden translations.

   Let $K$ be the image of $\Gamma$ in $R$. If $K=1$ the affine problem descends to $Q_0$. Use [vector](../6_vectors/6_affine.md#6_vectors/6_affine::thm::vector) with [top](../8_structure/1_matching.md#8_structure/1_matching::lem::top) and pull back. Otherwise $K$ is nontrivial and normal in $R$, with parameter at most $\eta$ by [parameters](../1_groups/1_presentations.md#1_groups/1_presentations::def::parameters). Test by linear equations on generators for $f(g)=t^g-t$ with the linear action. If it holds, transport $t$ to $t+v$ in $D$. If it fails, use the nonprincipal problem. Each successive answer is pulled back to the actual pair group and translated before passing to the next step. $\blacksquare$

---

## Nonprincipal equations

<a id="9_abelian/1_equations::def::data"></a>`def::data` << [def::layer](#9_abelian/1_equations::def::layer), [def::parts](#9_abelian/1_equations::def::parts), [6_vectors/6_affine::def::affine_action](../6_vectors/6_affine.md#6_vectors/6_affine::def::affine_action)

**Definition (Orbit sums).**
Use the nonprincipal case of [equation](#9_abelian/1_equations::prop::equation). Thus $R$ acts faithfully and simply on $V$, $K$ is its nontrivial normal subgroup induced by $\Gamma$, and the cocycle $f$ descends to $R$. By [unique_minimal](../6_vectors/6_affine.md#6_vectors/6_affine::lem::unique_minimal) the unique minimal normal subgroup
$$
                       U=T_1\times\cdots\times T_r
$$
is contained in $K$. Its factors are isomorphic nonabelian simple groups of order at most $2^\eta$. Put $V_j=[T_j,V]$, the span of the differences under $T_j$. By [local_affine](../6_vectors/6_affine.md#6_vectors/6_affine::lem::local_affine) they give a direct sum decomposition of $V$.

For an orbit $O$ of $K$ on the factors, use $U_O=\prod_{j\in O}T_j$ and $V_O=\bigoplus_{j\in O}V_j$. The group $R$ permutes the summands $V_O$ transitively since it is transitive on the factors and normalizes $K$. The group $D$ therefore permutes them via $Q_0$.

Let $B_O$ be the conjugation image of the setwise stabilizer $R_O$ on $U_O$, and let $K_O$ be the image of $K$ in $B_O$.

---

<a id="9_abelian/1_equations::lem::faithful"></a>`lem::faithful` << [def::data](#9_abelian/1_equations::def::data), [8_structure/1_matching::def::local](../8_structure/1_matching.md#8_structure/1_matching::def::local), [def::layer](#9_abelian/1_equations::def::layer)

**Lemma (Faithful local and constituent images).**
The induced affine and linear actions of $R_O$ on $V_O$ both have image isomorphic to $B_O$. On any simple $K$-constituent of $V_O$ the image of $K$ is isomorphic to $K_O$. For some participating local index $i$, this last group is a section of $P_i/F_i$, and $B_O$ is a local group with
$$
 |O|\le \log |K_O|\le\log |P_i|\le M_0,\qquad
                  \sum_O \log |K_O|\le16\eta\dim V .
$$

**Proof.**

1. **Affine kernel.** An element centralizing $U_O$ centralizes every $T_j$ in the orbit, hence is trivial on each $V_j$ even affinely by the centralizer argument in [local_affine](../6_vectors/6_affine.md#6_vectors/6_affine::lem::local_affine). Conversely a linear identity on $V_O$ centralizes $U_O$, since $U_O$ acts faithfully on this sum. Each $T_j$ acts nontrivially there, and every normal subgroup of a product of nonabelian simple groups is a product of factors. The linear and affine kernels therefore both equal $C_{R_O}(U_O)$.

2. **Simple constituent.** The restriction to $K$ is semisimple by summing the translates of a simple submodule under $R$. Take a simple submodule $X$ of $V_O$ for $K$. Its restriction to $U_O$ is a sum of nontrivial singleton supports from $O$, and the set of those supports is invariant under the transitive action of $K$ on $O$. Thus all factors occur and $U_O$ acts faithfully on $X$.

   The kernel of $K$ on $X$ centralizes $U_O$, and that centralizer acts trivially on the whole of $V_O$. This gives precisely $K_O$.

   Indeed the kernel on $X$ is normal in $K$. Its commutator with $U_O$ acts trivially on $X$ and lies in $U_O$, so this commutator is trivial by faithfulness of $U_O$ on $X$. The reverse inclusion is the centralizer calculation in the preceding step.

3. **Support in the local layer.** Pull $X$ back along $\Gamma\to K$. The module $V$ is a subquotient of the elementary layer as a $\Gamma$-module. The linear action on that layer comes from the first projection of the pair group, and subsequent restrictions preserve the subquotient description. Thus $X$ occurs in a composition series of some local summand $M_i'$. By [layer](#9_abelian/1_equations::def::layer) its action factors through the image of $\Gamma$ in $P_i/F_i$, proving the section claim.

   To **find** a supporting index, take a simple constituent $X$ of $V_O$ as a $\Gamma$-module via the action through $K$. For the same list of generators of $\Gamma$, compute the simple factors of each $M_i'$ by [module_factors](../2_algebra/1_fields.md#2_algebra/1_fields::prop::module_factors). Compare them with $X$ by [module_isomorphism](../2_algebra/1_fields.md#2_algebra/1_fields::lem::module_isomorphism). The subquotient argument guarantees a match. Choose one such $i$ and keep the two module identifications. The computation is on the modules of the current subgroup, including every restriction already made by the earlier equations.

   Let $\pi_i$ be projection of $\Gamma$ to $P_i/F_i$ and let $\kappa_O$ be its action map to $K_O$. Since $\ker\pi_i$ acts trivially on $M_i'$, it acts trivially on $X$. The kernel computation in step 2 gives $\ker\pi_i\le\ker\kappa_O$. To evaluate $\pi_i(\Gamma)\to K_O$, lift to $\Gamma$ and apply $\kappa_O$. This is well defined and onto. Thus the section and its supporting parent are supplied explicitly even if the choice of supporter is not unique.

   The image $K_O$ contains all inner maps on $U_O$ and is transitive on the positions. So is $B_O$, a section of $R$ with parameter at most $\eta$. Its local action uses the disjoint union of their domains $\Delta(T_j)$ by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). The first size estimates follow from the inner maps and the section claim. For the sum, [primitive](../1_groups/2_sections.md#1_groups/2_sections::lem::primitive) bounds the position log order by $14\eta |O|$. Two-generation<sup>[GK](../references.md#references::ref::GK)</sup> bounds the individual automorphism costs by $2\eta$ each, and $r\le\dim V$. $\blacksquare$

---

<a id="9_abelian/1_equations::prop::nonprincipal"></a>`prop::nonprincipal` << [def::data](#9_abelian/1_equations::def::data), [def::preliminary](#9_abelian/1_equations::def::preliminary), [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available)

**Proposition (Nonprincipal children).**
One nonprincipal equation requires at most one preliminary task R, of mass at most $\dim V\log p$, with coordinates $K_O$. Those coordinates are mutually isomorphic. Each acts faithfully on a simple prime-field module of dimension at most $\dim V_O$. Other intersections for this equation use relative requests over the top or a local group.

**Proof.**

1. **Affine transport.** The equation transports zero to the given vector in the affine action. For each ordered pair of orbit sums choose a transporter in $D$, and use its inverse to align the target. On the source summand the remaining action factors through $B_O$ by [faithful](#9_abelian/1_equations::lem::faithful). Obtain the affine matrices by lifting its generators. Use [vector](../6_vectors/6_affine.md#6_vectors/6_affine::thm::vector) on this local group, with short requests as in [top](../8_structure/1_matching.md#8_structure/1_matching::lem::top). Pull back the complete answer to the source stabilizer in $D$ and undo the alignment. This gives every entry of [parts](#9_abelian/1_equations::def::parts).

2. **Preliminary task.** Apply [copies](#9_abelian/1_equations::lem::copies) with charge $v_O=\dim V_O\log p$. The charges sum to the claimed bound. The conjugation symmetry before imposing any successful top restrictions identifies the $K_O$, and [faithful](#9_abelian/1_equations::lem::faithful) supplies their simple faithful actions. Factor computations and identifications use [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) and [compute](../7_height/3_closure.md#7_height/3_closure::thm::compute). There is no need to enumerate the possibly large groups $B_O$. $\blacksquare$
