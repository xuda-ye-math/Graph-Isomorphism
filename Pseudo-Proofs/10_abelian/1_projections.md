---
namespace: 10_abelian/1_projections
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../3_algebra/1_fields.md
  - ../3_algebra/4_affine.md
  - ../7_vectors/4_sources.md
  - ../7_vectors/5_entries.md
  - ../7_vectors/6_affine.md
  - ../8_restriction/1_tables.md
---

# A common translation and its block projections

Keep the four tables and the paired cover of [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover). In an elementary abelian layer, choosing a repair in every row amounts to choosing a vector in a direct sum. Only a subspace of those choices comes from a single group element. We use the quotient by that subspace as in [HJ](../references.md#references::ref::HJ) and [ADS](../references.md#references::ref::ADS). The projections of [ADS](../references.md#references::ref::ADS) then place each comparison on one original block. We construct a permutation source for the moving sum and use the classical relative affine algorithm on each block.

## Independent and simultaneous choices

<a id="10_abelian/1_projections::def::translations"></a>`def::translations` << [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Definition (The space of common corrections).**
Suppose $\operatorname{Rad}(K)\ne1$. Choose a minimal nontrivial $G$-normal subgroup $S$ inside this radical, which is normal in $G$. It is elementary abelian since it is solvable and minimal normal. Its characteristic $p$ satisfies $p\le d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). The radical, $S$ and prime-field coordinates are available by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) and [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). Set
$$
 \bar G=G/S,\qquad \bar K=K/S,\qquad
 J_i=S\cap A^{xx}_{ii},\qquad
 U=\bigoplus_{i\in I} S/J_i,\qquad
 \delta:S\longrightarrow U,\quad \sigma\longmapsto(\sigma+J_i)_{i\in I}.
$$
We assume that every element of $\bar G$ passes the projected cross comparison. Otherwise return at once by [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Denote $U/\delta(S)$ by $W$. In vector formulas use addition in $S$ and right multiplication by matrices.

---

<a id="10_abelian/1_projections::lem::common"></a>`lem::common` << [def::translations](#10_abelian/1_projections::def::translations), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Lemma (Affine comparison).**
There is a computable affine action of $\bar G$ on $W$ and a vector $w$ with
$$
          Sg\cap\mathcal T^{xy}(A)\ne\varnothing
                   \quad\Longleftrightarrow\quad
                         0^{\bar g}=w,\qquad \bar g=Sg .
$$
If the comparison is full, linear algebra recovers $\mathcal T^{xy}(A)$ including its source subgroup.

**Proof.**

1. **Coordinates.** In the action of [symbols](../8_restriction/1_tables.md#8_restriction/1_tables::lem::symbols), write $x_i^\sigma$ as $\sigma+J_i$. For each $g$ and $j=i^g$ choose $a\in A^{xx}_{ij}$ in $Sg$ by [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Conjugation by $a$ takes $J_i$ to $J_j$ and agrees on $S$ with conjugation by $g$. Using $\sigma g=a(a^{-1}g)(g^{-1}\sigma g)$ gives the coordinate map
   $$
          \sigma+J_i\longmapsto \sigma^g+(a^{-1}g)+J_j .
   $$
   The offset is viewed in the additive group $S$. Another lift $a$ changes it by an element of $J_j$. These coordinate maps compose since they describe the actual action on the orbits of the symbols. In particular they define an affine action of $G$ on the list of coordinates in $U$.

2. **The quotient.** Each $\sigma\in S$ acts by translation by $\delta(\sigma)$, and the linear part for $g$ carries $\delta(\sigma)$ to $\delta(\sigma^g)$. Thus $W$ has the asserted action of $\bar G$. From each $A^{xy}_{ii}\cap S$ take one representative, possible by the projected identity. They give a vector $y_*\in U$ representing the target. Its class is $w$. A representative $g$ can be corrected exactly when
   $$
                       \delta(\sigma)=y_*-0^g \quad\text{in }U
   $$
   has a solution, since $0^{g\sigma}=0^g+\delta(\sigma)$ and $gS=Sg$. This proves the equivalence.

3. **Full comparison.** Testing the identity and generators suffices since the comparison is a transporter. If all pass, solve the displayed systems for a lift of the identity and of each generator of $\bar G$. The source kernel in $S$ is $\ker\delta$. Apply [fibers](../8_restriction/1_tables.md#8_restriction/1_tables::lem::fibers). All matrices can be built using the row lifts just described on generators. $\blacksquare$

---

<a id="10_abelian/1_projections::lem::moving"></a>`lem::moving` << [def::translations](#10_abelian/1_projections::def::translations), [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [7_vectors/4_sources::def::source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source)

**Lemma (A source with moving rows).**
For nonempty $I$ the linear part on $W$ has a permutation source of degree at most $2s|I|$, where $s$ is the original degree of $H$.

**Proof.**

Let $E$ be the inverse image of $S$ in $\widetilde G$, so $E/R=S$. On $|I|$ copies of the paired domain take independent copies of $E$. Also let $h\in\widetilde G$ send $(i,a)$ to $(i^h,a^h)$, using the paired permutation on the second coordinate. These diagonal permutations including the row movement form a copy of $\widetilde G$. Together with $E^I$ they generate a permutation group $Y$ of degree $2s|I|$.

Both $E^I$ and $R^I$ are normal in $Y$. On the elementary section $E^I/R^I$ conjugation by the diagonal copy takes the entry $t$ at $i$ to $t^h$ at $i^h$. This is the required moving sum $S^I$. Quotient first by $\bigoplus_i J_i$ and then by $\delta(S)$ as in [common](#10_abelian/1_projections::lem::common). Both are invariant at their respective stages, and the resulting linear action factors through $\bar G$. These are precisely operations of [source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source). The offsets are computed separately. On an empty row set every element already passes. $\blacksquare$

---

## A simple comparison with a failure

<a id="10_abelian/1_projections::lem::failure"></a>`lem::failure` << [def::translations](#10_abelian/1_projections::def::translations), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action), [7_vectors/4_sources::def::source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (Retaining an obstruction).**
Assume an implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle). Suppose some element fails the comparison on $W$. Either a restriction is obtained using at most one relative affine transport over $P_0$, or one reaches a simple nonzero $\mathbb F_p\bar G$-module $V$, a cocycle $c$ for its representation $\rho$, and an equation $c(g)=w'$ on $\bar G$. Every image in $\bar G$ of an original cross match satisfies it and at least one element fails. In this last case
$$
        M=\rho(\bar K)\ne1,\qquad c|_{\bar K}
                      \text{ factors through }M .
$$
Every module used inherits the source of [moving](#10_abelian/1_projections::lem::moving).

**Proof.**

1. **One smaller space.** Use [module_factors](../3_algebra/1_fields.md#3_algebra/1_fields::prop::module_factors) to find a nonzero proper invariant subspace $X$ if the current module is reducible. Test the comparison on the quotient by $X$. If some element fails there, keep just the quotient comparison. Otherwise the identity and generator tests show that the target and all offsets lie in $X$. Restrict to $X$. In both cases solutions survive, some element still fails and dimension decreases. The field is already prime. No branching or group restriction is needed to reach a simple module.

2. **Translations on the kernel.** Write the resulting comparison as $0^g=c(g)=w'$ with $g\in\bar G$. Compute $Z=\bar K\cap\ker\rho$ by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). It is normal in $\bar G$. If $c(Z)\ne0$, solve this simple comparison completely by [translation_kernel](../3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel). Simplicity gives $c(Z)=V$, so the answer is nonempty. It is proper because some element fails. Pull it back along $G\to\bar G$. If $c(Z)=0$, the affine action descends through $Z$. In particular $c|_{\bar K}$ depends only on $M$.

3. **Trivial image.** If $M=1$, the entire affine action factors through $\bar G/\bar K=P_0$. Solve the comparison by [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) and pull back, again retaining the failure. The module is obtained by subspaces, quotients and images with trivial kernel action from [moving](#10_abelian/1_projections::lem::moving), so [inherit](../7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit) applies here and in the remaining case. $\blacksquare$

---

<a id="10_abelian/1_projections::def::projections"></a>`def::projections` << [def::translations](#10_abelian/1_projections::def::translations), [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Definition (Original block kernels on a simple module).**
In the last case of [failure](#10_abelian/1_projections::lem::failure), let $M_\alpha$ be the image of $F_\alpha$ under
$$
                  K_0\longrightarrow \bar K\xrightarrow{\rho} M .
$$
These are normal subgroups of $M$. Conjugation by $\rho(g)$ takes $M_\alpha$ to $M_{\alpha^g}$. Write $V_\alpha=V^{M_\alpha}$ and $[V,M_\alpha]$ for the span of $v z-v$ over $v\in V,z\in M_\alpha$. We will use the projection $\Pi_\alpha$ onto $V_\alpha$ along $[V,M_\alpha]$. Denote the descended cocycle on $M$ by $c_M$.

---

<a id="10_abelian/1_projections::lem::separate"></a>`lem::separate` << [def::projections](#10_abelian/1_projections::def::projections), [def::translations](#10_abelian/1_projections::def::translations)

**Lemma (Separating linear and affine tests).**
The projections exist, are computable by linear algebra, and satisfy
$$
 \bigcap_\alpha\ker\Pi_\alpha=0,\qquad
 \Pi_\alpha\rho(g)=\rho(g)\Pi_{\alpha^g},\qquad
 c_M(z)\Pi_\alpha=0\quad(z\in M_\alpha).
$$

**Proof.**

1. **Splitting.** The restriction of a simple module to a normal subgroup is semisimple. Indeed the translates of a simple submodule span a nonzero invariant subspace and hence span the module. Apply this first to $M\trianglelefteq\rho(\bar G)$ and then to $M_\alpha\trianglelefteq M$. On a simple $M_\alpha$-summand the action is either trivial or has zero fixed space and differences spanning the summand.

   Thus $V=V_\alpha\oplus[V,M_\alpha]$. Compute the fixed space and the differences using generator matrices. Conjugation carries both summands to the corresponding ones at $\alpha^g$, giving the matrix identity. In particular $\Pi_\alpha$ commutes with $M$.

2. **Joint kernel.** Enumerate the original blocks $\alpha_1,\ldots,\alpha_b$ and start with $E_0=E$ of [moving](#10_abelian/1_projections::lem::moving). Set $E_j=E_{j-1}\cap F_{\alpha_j}$. The chain ends in $1$ by [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover). Its terms are normal in $K_0$. Since $[E_{j-1},F_{\alpha_j}]\le E_j$, each successive section is centralized by its corresponding $F_{\alpha_j}$.

   The group $K_0$ fixes all rows. Take $U_j=(E_jR/R)^I$ in the moving sum $S^I$. Every simple $M$-summand of $V$ is a simple $K_0$-subquotient $B/C$ of this sum since $K_0$ maps onto $M$. The induced filtration
   $$
               \bigl((B\cap U_j)+C\bigr)/C,\qquad 0\le j\le b
   $$
   runs from $B/C$ to zero and drops just once by simplicity. If it drops at $j$, then $F_{\alpha_j}$ acts trivially on $B/C$ since it centralizes $U_{j-1}/U_j$. Thus some $M_\alpha$ fixes this whole summand. We used the trivial intersection on the original cover, without assuming it for the images of its kernels.

   On each simple $M$-summand of $V$, the fixed space of a normal $M_\alpha$ is either the entire summand or zero. In the latter case differences span the summand, so $\Pi_\alpha$ vanishes there. At least one projection is the identity there. The direct sum proves the joint kernel assertion.

3. **Offsets.** Fix $z\in M_\alpha$ and a minimal normal subgroup $D$ of $M$. If $D\le M_\alpha$, it fixes $c_M(z)\Pi_\alpha$. Otherwise $D$ centralizes $M_\alpha$ because their intersection is trivial. For $h\in D$ compare $c_M(zh)$ and $c_M(hz)$ by the right cocycle law. Commuting the projection with $M$ gives
   $$
      c_M(z)\Pi_\alpha(h-1)=c_M(h)(z-1)\Pi_\alpha=0.
   $$
   The last equality follows from the definition of the difference space. Thus the projected offset is fixed by the socle of $M$, the subgroup generated by all its minimal normal subgroups. This socle is nontrivial and normal in $\rho(\bar G)$ since it is characteristic in $M$. Its fixed space is zero by simplicity of $V$ and faithfulness of the image group. This completes the projection argument of [ADS](../references.md#references::ref::ADS). $\blacksquare$

---

<a id="10_abelian/1_projections::prop::abelian"></a>`prop::abelian` << [def::translations](#10_abelian/1_projections::def::translations), [def::projections](#10_abelian/1_projections::def::projections), [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [7_vectors/4_sources::def::source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Proposition (One elementary abelian step).**
Assume an implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle). When $\operatorname{Rad}(K)\ne1$, a restriction is obtained with at most one descent to $\bar G=G/S$. The new rows are either the current rows or the original blocks. Each local affine transport uses a subgroup of $P_0$ or $P_0\times L_\alpha^2$ and prime-field dimension at most $|I|\log|S|$.

**Proof.**

1. **Projected arrows.** Use the early exits of [translations](#10_abelian/1_projections::def::translations), [common](#10_abelian/1_projections::lem::common) and [failure](#10_abelian/1_projections::lem::failure) when they apply. Otherwise, for $g\in\bar G$ carrying $\alpha$ to $\beta$, use the map
   $$
                V_\alpha\longrightarrow V_\beta,\qquad
                  v\longmapsto v\rho(g)+c(g)\Pi_\beta .
   $$
   By [separate](#10_abelian/1_projections::lem::separate) this is the projection of the original affine map at its target, and projecting a vector at its source before applying the displayed map gives the same result. The cocycle law therefore makes these maps a right action on the disjoint union of the spaces. Build the four actual transporter tables for the two lists $0$ and $w'\Pi_\alpha$.

   Passing all cross rows means $c(g)\Pi_{\alpha^g}=w'\Pi_{\alpha^g}$ for every $\alpha$. Since the projections separate vectors, this is precisely $c(g)=w'$. In particular some element of $\bar G$ fails.

2. **Computing one entry.** If reachable, choose $t\in\widetilde G$ carrying $\alpha$ to $\beta$. Move the target back by the displayed bijection for $t^{-1}$. The stabilizer $\widetilde G_\alpha$ has a map to $P_0\times L_\alpha^2$ with kernel exactly $F_\alpha$. This kernel fixes $V_\alpha$ pointwise for the affine action. Its linear image lies in $M_\alpha$, and its projected offset is zero by [separate](#10_abelian/1_projections::lem::separate).

   Thus the stabilizer action descends to the actual joint image. Both this image and $P_0$ lie in $\widehat\Gamma_d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Work on $\widetilde G_\alpha$ before either projection. The inverse image $E$ of $S$ need not be contained in $F_\alpha$, so the joint image need not be a quotient of $\bar G_\alpha$.

   Its linear part inherits the source of [moving](#10_abelian/1_projections::lem::moving) by restricting to the lifted stabilizer and its invariant subspace $V_\alpha$, then passing to the image. In the size $N$ retain $s,|I|,d$ and all explicit matrix data. The source degree is at most $2s|I|\le2N^2$. Use [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) on the joint image, with matrices read on lifts. A zero space requires only the block test. Pull the full result back to $\widetilde G_\alpha$, append $t$ on the right and take its image in $\bar G$. This gives exactly the desired entry since the original maps on spaces were defined on $\bar G$. Unreachable pairs have empty entries.

3. **Return.** Descend only on these four tables in $\bar G$ and return the pullback immediately. Their failure excludes a full-group reply and every original match passes them. The dimension bound follows from $\dim U\le |I|\log|S|$. The number of local affine transports after the simple comparison is at most $4|\mathcal B|^2$ in this case and at most one in the trivial-image case. $\blacksquare$
