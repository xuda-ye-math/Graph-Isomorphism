---
namespace: 5_positions/15_actions
imports:
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../3_algebra/1_fields.md
  - ../3_algebra/3_models.md
  - 6_components.md
  - 7_movement.md
  - 8_supplement.md
  - 10_kernels.md
  - 12_tree.md
  - 13_products.md
  - 14_passive.md
---

# Two representations for the same position

A natural classical model is useful for measuring movement. Substituting this model at every change can multiply the total width by a constant at each iteration. To avoid this loss we keep a second record of the same group. One representation inherits its space from disjoint summands of the previous one. The other uses the natural model.

<a id="5_positions/15_actions::def::pair"></a>`def::pair` << [5_positions/12_tree::def::gap](12_tree.md#5_positions/12_tree::def::gap), [5_positions/14_passive::def::small](14_passive.md#5_positions/14_passive::def::small), [3_algebra/3_models::def::classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical)

**Definition (Widths and quadratic weight).**
Fix the original integer $\mathfrak r$ and $B_\star=\lceil\mathfrak r^{7/4}\rceil$ from [small](14_passive.md#5_positions/14_passive::def::small). A nonabelian simple group is large in this section if its log order is greater than $B_\star$. Use a current group $H$ in a product of a small passive group $P_0$ and active named groups $G_i$. Give each active position two representations with central kernels in characteristic $p$,
$$
     \psi_i:G_i\longrightarrow\operatorname{GL}_{a_i}(q_i),\qquad
     \eta_i:G_i\longrightarrow\operatorname{GL}_{n_i}(Q_i).
$$
The passive group is presented on its actual factors, including the original solvable factor. For the active positions put
$$
   w_i=a_i\lceil\log q_i\rceil\le\mathfrak r,\qquad
   W_a=\sum_iw_i,\qquad U=\sum_i n_i^2\log Q_i,\qquad
   z=\sum_i\log|\ker\psi_i|.
$$
Assume the gap of [gap](12_tree.md#5_positions/12_tree::def::gap) with movement measured by $\eta_i$, testing only perfect groups trivial on $P_0$. The statements about large factors below are for all sufficiently large $\mathfrak r$. The bounded range will be handled by enumeration.

---

## A bound for the part which becomes passive

<a id="5_positions/15_actions::lem::tensor"></a>`lem::tensor` << [def::pair](#5_positions/15_actions::def::pair), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Dimensions of component representations).**
Suppose a central product $E$ of quasisimple groups with simple quotients $T_1,\ldots,T_l$ acts faithfully and completely reducibly on a $b$-space over $\mathbb F_q$. Then
$$
                 \sum_{j=1}^l\sqrt{\log |T_j|}\le b\sqrt{\log q}.
$$
On any absolutely simple constituent of this action, each active tensor factor of dimension $h$ belonging to $T_j$ satisfies $\log|T_j|\le hb\log q$.

**Proof.**

1. **One component over the original field.** For a simple $\mathbb F_q$-constituent $X$ of a component, let its commuting field have degree $f$ over $\mathbb F_q$. Put $h=\dim_{\mathbb F_{q^f}}X$. By [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) this gives an absolutely simple action, and over the closure $X$ splits into its $f$ conjugate summands of dimension $h$. This follows also by splitting the center of the image algebra $\operatorname{Mat}_h(\mathbb F_{q^f})$ over the closure. If the action is nontrivial its image still covers $T_j$, since a proper normal subgroup of a quasisimple group is central. Thus
   $$
                       \log|T_j|\le h^2 f\log q\le hb\log q .
   $$
   Restriction to a component is semisimple by normality. All absolute constituents of that component arise from such rational constituents.

2. **Charging the dimensions together.** Work first on one simple $\mathbb F_q E$-summand of dimension $b'$. Over a commuting field of degree $f'$ it becomes absolutely simple of dimension $b'/f'$. Over the closure this last module is a tensor product of simple modules for the components, by the evaluation argument of [geometric](6_components.md#5_positions/6_components::lem::geometric) on their external product. Denote the active dimensions by $h_j\ge2$. The active set is unchanged across all $f'$ conjugates, since triviality is preserved by Frobenius.

   The Frobenius power of exponent $f'$ fixes the isomorphism type of each individual component module in this tensor. Indeed it fixes the full representation, and its restriction to the component is a sum of copies of that one type. For a component with rational commuting-field degree $f$, the $f$ absolute conjugate types are distinct, since the central field has different embeddings in the corresponding matrix blocks. Thus $f$ divides $f'$ and in particular $f\le f'$.

   For this summand we obtain
   $$
          \sum_{j\ {\rm active}}\sqrt{\log |T_j|}
              \le \sqrt{f'\log q}\sum_{j\ {\rm active}} h_j
              \le \sqrt{f'\log q}\,(b'/f')
              \le b'\sqrt{\log q}.
   $$
   Here the sum of any nonempty list of integers at least two is at most their product, with equality allowed for one or two entries. Every component is active somewhere by faithfulness. Adding the estimates proves the result. $\blacksquare$

---

<a id="5_positions/15_actions::lem::order"></a>`lem::order` << [def::pair](#5_positions/15_actions::def::pair), [5_positions/14_passive::def::small](14_passive.md#5_positions/14_passive::def::small)

**Lemma (Order of a small completely reducible image).**
If $L\le\operatorname{GL}_d(q)$ is small, completely reducible, and $d\lceil\log q\rceil\le\mathfrak r$, then
$$
                   \log|L|=O(\mathfrak r^{7/8}d\lceil\log q\rceil).
$$
The empty space contributes zero.

**Proof.**

1. **The index.** The normal $p$-core is trivial. It fixes a nonzero vector on every simple constituent and hence fixes every constituent by normality. For $0<d<71$ use $\log|L|\le d^2\log q$. For $d\ge71$ view the group over the algebraic closure and use Theorem A of [Collins](../references.md#references::ref::Collins). There is an abelian normal subgroup $N$ and the normal central product $E$ of the components of Lie type in characteristic $p$ with $[L:NE]\le(d+2)!$. This uses the larger of the two factorial bounds and makes no assertion about equality.

   An abelian normal subgroup has trivial $p$-part, hence is simultaneously diagonalizable over the closure. Its matrix span has dimension at most $d$, since extension does not change rank. Its order is at most $q^d$. This applies both to $N$ and to $Z(E)$, which is normal in $L$.

2. **Components.** Restriction to $E$ is completely reducible by normality. Write $E/Z(E)=\prod_j T_j$. Each $\log|T_j|\le B_\star$ by [sections](14_passive.md#5_positions/14_passive::lem::sections). Apply [tensor](#5_positions/15_actions::lem::tensor) to obtain
   $$
       \begin{aligned}
        \log|L|&\le\log((d+2)!)+2d\log q+
                    \sqrt{B_\star}\sum_j\sqrt{\log |T_j|}\\
               &\le O(d\log(d+2))+2d\log q+d\sqrt{B_\star\log q}.
       \end{aligned}
   $$
   Since $d\le\mathfrak r$ and $\sqrt{B_\star}=O(\mathfrak r^{7/8})$, this proves the estimate. Only the order bound uses the existence statement from [Collins](../references.md#references::ref::Collins). The group algorithm below uses the solvable radical and minimal normal subgroups directly. $\blacksquare$

---

## The large components of one inherited representation

<a id="5_positions/15_actions::lem::high"></a>`lem::high` << [def::pair](#5_positions/15_actions::def::pair), [5_positions/14_passive::def::small](14_passive.md#5_positions/14_passive::def::small), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (Locating all large components).**
Fix a position, suppress its subscript and write $a,q,w$ for its inherited data. In the image of the current projection under $\psi$ divide out the normal $p$-core to obtain $G$ acting on its semisimplification $M$ of dimension $a$. There is a computable normal central product $E\le G$ of quasisimple groups over large simple factors, with $G/E$ small. Every one of these factors $T$ has a constructible classical model of dimension $h$ over a field of size $Q$ in characteristic $p$, with
$$
       B_\star<\log|T|\le h^2\log Q\le64\log|T|,\qquad
                h\log Q=O(\log\mu(T))=O(\mathfrak r).
$$
In particular $h=\Omega(\mathfrak r^{3/4})$.

**Proof.**

1. **The semisimple image.** The kernel on a composition series is a normal $p$-subgroup by triangularity. Conversely the normal $p$-core acts trivially on all simple factors by the fixed-vector argument. Thus $G$ acts faithfully on their direct sum $M$. Take $R=\operatorname{Rad}(G)$ and decompose the socle of $G/R$ as a product of $l$ simple factors. Its centralizer is trivial by the argument of [upper_action](8_supplement.md#5_positions/8_supplement::lem::upper_action).

   The socle preimage maps onto this product. A composition flag for that preimage on $M$ has solvable common kernel on its factors. By [rank_rules](6_components.md#5_positions/6_components::lem::rank_rules) and [linear_rank](6_components.md#5_positions/6_components::thm::linear_rank) we have $l\le 7a$. Each simple factor satisfies $\log\mu(T)\le a\log q$ by [degree](6_components.md#5_positions/6_components::lem::degree) on the vectors. Conjugating the factors, and then using the outer bound of [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action), gives
   $$
          \log[G/R:\operatorname{Soc}(G/R)]
                  \le\log(l!)+l\log(3\mathfrak r)
                  =O(a\log(\mathfrak r+2))< B_\star .
   $$
   Thus every large composition factor occurs in the socle. The inequality is uniform for sufficiently large $\mathfrak r$.

2. **The actual components.** By [alternating](7_movement.md#5_positions/7_movement::lem::alternating) an alternating section has degree at most $63a$, so its log order is $O(\mathfrak r\log(\mathfrak r+2))$. A nonalternating simple section of index $\mu(T)\le(\mathfrak r+2)^{16}$ has log order $O(\log^2(\mathfrak r+2))$ by [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models). Neither can be large. Take the preimage in $G$ of the product of all large socle factors. This is normal in $G$. For each of its individual factors take the terminal derived group $F_j$ of the pure preimage. The $F_j$ are permuted by $G$ and normal in the product preimage.

   Restrict $M$ to that normal preimage and then to each $F_j$. Both restrictions are completely reducible by normality at each step and remain so over the closure. Apply [central](13_products.md#5_positions/13_products::lem::central) with solvable kernel $F_j\cap R$. On each absolutely simple constituent this kernel acts by scalars. For each $r\in R$ the commutator on $F_j$ therefore vanishes by perfection, as in [commuting](13_products.md#5_positions/13_products::lem::commuting).

   Faithfulness on $M$ gives $[F_j,R]=1$ in $G$. Each $F_j$ is quasisimple and distinct ones commute by the same central-commutator argument as in [product_change](13_products.md#5_positions/13_products::thm::product_change). Their product $E$ is normal and maps onto the full large subproduct with central kernel. The remaining composition factors of $G/E$ are small by step 1 and the solvability of $R$.

3. **The model.** For a large $T$ the small-order alternative of [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models) is excluded since $\log\mu(T)\le\mathfrak r$. Use the returned model. Conjugating the linear span of the matrices of $F_j$ in $M$ gives a faithful representation of $T$ in dimension at most $a^2$. A different model characteristic would give $h\log Q=O(\log(\mathfrak r+2))$ by [cross](13_products.md#5_positions/13_products::lem::cross) and hence log order $O(\log^2(\mathfrak r+2))$. This is impossible. The displayed bounds now follow from [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic), and dividing $B_\star$ by the bound on $h\log Q$ gives the dimension estimate. $\blacksquare$

---

<a id="5_positions/15_actions::lem::split"></a>`lem::split` << [def::pair](#5_positions/15_actions::def::pair), [5_positions/14_passive::def::small](14_passive.md#5_positions/14_passive::def::small)

**Lemma (Disjoint inherited dimensions).**
In [high](#5_positions/15_actions::lem::high) put
$$
       M_0=M^E,\qquad M_1=[M,E],\qquad
       d=\dim M_0,\qquad b=\dim M_1 .
$$
These spaces give a $G$-invariant direct sum. Each nontrivial simple $E$-constituent has just one active component and dimension at least $\mathfrak r^{3/4}$. Write $L$ for the image on $M_0$ and $G_0$ for the subgroup of $G$ acting on $M_1$ by elements of $E$. Then $L$ is small, $G_0$ is normal and contains $E$, and
$$
       \log|L|=O(\mathfrak r^{7/8}d\lceil\log q\rceil),\qquad
       \log[G:G_0]+\log|Z(E)|=O(w/\sqrt{\mathfrak r}).
$$

**Proof.**

1. **The splitting.** Restriction to $E$ is semisimple by normality. On a nontrivial simple constituent the span of the differences is the whole constituent, whereas its fixed space vanishes. This proves the direct sum and its invariance. The image on $M_0$ factors through $G/E$ and is completely reducible. Apply [order](#5_positions/15_actions::lem::order) to obtain the estimate for $L$.

   The action on $M_1$ is faithful on $E$. For an active tensor factor over the closure of dimension $h'$ in $M_1$, [tensor](#5_positions/15_actions::lem::tensor) gives
   $$
              \mathfrak r^{7/4}\le B_\star<\log|T|
                              \le h'b\log q\le h'\mathfrak r.
   $$
   Thus $h'>\mathfrak r^{3/4}$. Two active factors in one absolutely simple constituent would force dimension greater than $\mathfrak r^{3/2}>a$. A simple constituent over $\mathbb F_q$ splits into conjugates with the same active set. It too sees just one component. If there are $l_1$ components, faithfulness yields $l_1\le b/\mathfrak r^{3/4}$.

2. **The centralizer.** Extend the matrix centralizer equations on $M_1$ to the closure. Their solution space has the same dimension there. By Schur's lemma the dimension of the algebra centralizing $E$ is the sum of squared multiplicities of the absolutely simple constituents. Their multiplicities sum to at most $b/\mathfrak r^{3/4}$. Consequently the log order of the invertible centralizer is at most
   $$
              b^2(\log q)/\mathfrak r^{3/2}\le w/\sqrt{\mathfrak r}.
   $$
   This includes $Z(E)$ by faithfulness.

3. **Removing the outer maps.** First fix component names and remove outer actions. This costs log index at most
   $$
              \log(l_1!)+l_1\log(3\mathfrak r)
                  =O\bigl(b\log(\mathfrak r+2)/\mathfrak r^{3/4}\bigr)
                  =O(w/\sqrt{\mathfrak r})
   $$
   by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Cancel the remaining inner actions by one element of $E$. An automorphism of the perfect $E$ identical modulo its center is the identity, since the discrepancy is a homomorphism to the center. Thus the corrected element centralizes $E$. On $M_1$ this leaves at most the number of choices in step 2. The preimage of the $E$-image on $M_1$ is normal because $E$ is normal. This is $G_0$ and proves the result. For $b=0$ there is no restriction and $E=1$. $\blacksquare$

---

## Returning to all positions at once

<a id="5_positions/15_actions::thm::two"></a>`thm::two` << [def::pair](#5_positions/15_actions::def::pair), [5_positions/10_kernels::def::image](10_kernels.md#5_positions/10_kernels::def::image), [5_positions/14_passive::def::small](14_passive.md#5_positions/14_passive::def::small)

**Theorem (One change with two representations).**
There is a normal subgroup $H_0\trianglelefteq H$ and an epimorphism
$$
                H_0\longrightarrow P'_0\times\prod_j T_j
$$
with kernel $N_1$. The passive image $P'_0$ is a subgroup of $P_0\times\prod_i L_i$, with the small $L_i$ of [split](#5_positions/15_actions::lem::split), omitting zero-dimensional terms. Each $T_j$ is large. There is a normal $p$-subgroup $D\le N_1$ of $H_0$ with
$$
      \log[H:H_0]=O(W_a/\sqrt{\mathfrak r}),\qquad
      N_1/D\le Z(H_0/D),\qquad
      \log|N_1/D|\le z+O(W_a/\sqrt{\mathfrak r}).
$$
For each $T_j$ one can construct a listed $G'_j$ over it with two representations $\psi'_j,\eta'_j$ as in [pair](#5_positions/15_actions::def::pair). Their parameters satisfy
$$
 \begin{aligned}
       \sum_i d_i\lceil\log q_i\rceil+\sum_j w'_j&\le W_a,
               & w'_j&\le\mathfrak r,\\
       n'_j\lceil\log Q'_j\rceil&\le C w'_j,
               & \sum_j(n'_j)^2\log Q'_j&\le C U/t,\\
       \log|G'_j|&\le C(n'_j)^2\log Q'_j,
               & \sum_j\log|\ker\psi'_j|&\le C W_a/\sqrt{\mathfrak r},\\
       \log\max_{g\in G'_j}|g|&\le Cw'_j .
 \end{aligned}
$$
Here $d_i=\dim M_{0,i}$. The constants are absolute. The data, excluding enumeration of the cosets of $H_0$, are computable in $2^{O(\mathfrak r^2)}N^{O(1)}$ work.

**Proof.**

1. **Joint images.** Let $X_i$ be the projection of $H$ in $G_i$. Use [high](#5_positions/15_actions::lem::high) and [split](#5_positions/15_actions::lem::split) on $\psi_i(X_i)$ at each position. Denote the semisimple image by $\bar G_i$ and its large central product by $E_i$. Impose all the restrictions of [split](#5_positions/15_actions::lem::split) on $M_{1,i}$ to obtain $H_0$. Its log index is at most the sum of the local bounds, giving the asserted estimate. In addition $H/H_0$ embeds into the product of the local quotients, each of log order $O(w_i/\sqrt{\mathfrak r})=O(\sqrt{\mathfrak r})$. Thus $H/H_0$ is small by [sections](14_passive.md#5_positions/14_passive::lem::sections), even when its own log order exceeds $B_\star$.

   The projection of $H_0$ in each $\bar G_i$ contains $E_i$. Indeed the quotient by that projection is an image of $H/H_0$, and a nontrivial image of any quasisimple component would still have its large simple quotient. On $M_{1,i}$ the projection is therefore exactly the image of $E_i$. This gives a homomorphism to $E_i$ by faithfulness there, and then to $E_i/Z(E_i)$.

   Take the joint image of all these simple projections. By [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals) it is a product of diagonal copies $\prod_j T_j$. Count each diagonal once. Simultaneously take the actual image $P'_0$ on the original passive coordinates and all $M_{0,i}$. It is small. The kernel of this passive projection maps onto the whole simple product. Its image is a normal subproduct and the quotient would be a quotient of $P'_0$. Any missing coordinate would give a large quotient of a small group. This proves the asserted joint surjectivity.

2. **The kernel on the old domains.** In $X_i$ the kernel of the map to $\bar G_i$ is a central extension of a $p$-group by $X_i\cap\ker\psi_i$. A Sylow $p$-subgroup $D_i$ of this kernel together with the central subgroup fills the kernel. It is unique and normal in $X_i$.

   The map $X_i/D_i\to\bar G_i$ has central kernel of size at most $|\ker\psi_i|$. Let $D$ in $H_0$ be the joint kernel on $P_0$ and every $X_i/D_i$. It embeds in the product of the $D_i$ and lies in $N_1$.

   The image in $\bar G_i$ of $N_1$ acts trivially on $M_{0,i}$ and by a member of $Z(E_i)$ on $M_{1,i}$. Hence it belongs to $Z(E_i)$ by faithfulness on their direct sum. The bound on $\log|N_1/D|$ follows by adding $\log|\ker\psi_i|+\log|Z(E_i)|$ over the positions using [split](#5_positions/15_actions::lem::split).

   We also need centrality in the group before taking matrix images. In $X_i/D_i$ take the terminal derived group $F_i$ of the full preimage of $E_i$. This is perfect, maps onto $E_i$ and together with the central kernel fills the preimage. An element above $Z(E_i)$ centralizes $F_i$ since the commutator is a homomorphism from $F_i$ to the central kernel.

   Each projected element of $H_0$ acts on $E_i$ by an inner map, by its action on $M_{1,i}$ and the trivial action of $E_i$ on $M_{0,i}$. Correct by an element of $F_i$. The corrected element centralizes $F_i$ by the same argument, hence centralizes every element above $Z(E_i)$. The correction itself commutes with those elements. Coordinatewise this proves $N_1/D\le Z(H_0/D)$.

3. **Two new representations.** For each diagonal $T_j$ choose one occurrence in one $E_i$. Choose a simple $\mathbb F_{q_i}E_i$-summand of $M_{1,i}$ detecting this occurrence. Its dimension and field give $a'_j,q'_j$. By [split](#5_positions/15_actions::lem::split) the chosen summands are disjoint, since each detects exactly one component. Thus their widths together with the $d_i$ terms satisfy the first line of the bounds. This step uses the original fields, including their rounding in the widths.

   Let $J_j$ be the image of the corresponding quasisimple component on this summand. It still covers $T_j$. Choose the model $\widetilde T_j$ of [high](#5_positions/15_actions::lem::high) with data $n'_j,Q'_j$. Use fixed identifications through the diagonal and form
   $$
                        G'_j=J_j\times_{T_j}\widetilde T_j .
   $$
   Use its two projections in that order. The kernels are central. Since $T_j$ is a section on the first summand, $\log\mu(T_j)\le w'_j$ by [degree](6_components.md#5_positions/6_components::lem::degree) on the vectors. By [high](#5_positions/15_actions::lem::high),
   $$
       n'_j\lceil\log Q'_j\rceil\le C_1 w'_j,\qquad
       \log|\ker\psi'_j|\le\log Q'_j
                     \le C_2w'_j/\mathfrak r^{3/4}.
   $$
   The first kernel uses only the scalars of the natural model. This gives the required sum bound. Every element order is at most the product of the orders of its two matrix images, hence its logarithm is $O(w'_j)$ by the matrix-power argument of [product_change](13_products.md#5_positions/13_products::thm::product_change). The center of $J_j$ lies in the endomorphism field of its simple module. Its log order is at most $w'_j$. Therefore
   $$
           \log|G'_j|\le \log|T_j|+w'_j+\log Q'_j
                              =O((n'_j)^2\log Q'_j),
   $$
   since $w'_j\le\mathfrak r<B_\star<\log|T_j|$.

4. **Contraction.** In the kernel of $H_0\to P'_0$ apply [simultaneous](7_movement.md#5_positions/7_movement::thm::simultaneous) to the surjection onto $\prod_j T_j$ from step 1. Every chosen perfect subgroup $Y_j$ has nontrivial image, acts trivially on the old passive coordinates and is subject to the gap. Apply the weighted estimate on each of the old $\eta_i$ modules. This gives
   $$
      4t\sum_j\log|T_j|
          \le\sum_i\sum_j(\log|T_j|)\operatorname{mov}_{\mathbb F_{Q_i}^{n_i}}
                                      (\eta_i((Y_j)_i))
          \le C_3 U .
   $$
   Now $(n'_j)^2\log Q'_j\le64\log|T_j|$ by [high](#5_positions/15_actions::lem::high). This proves the second line with one constant independent of the previous representations.

5. **Effectivity.** At each position work with the list of $X_i$ and with the matrices in its first image, which has order at most $q_i^{a_i^2}\le2^{\mathfrak r^2}$. Compute a composition series and the semisimple representation by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) on these images to obtain the coordinates of [high](#5_positions/15_actions::lem::high), testing the large threshold by integer orders, and take derived subgroups of their preimages.

   Fixed spaces and differences give the summands of [split](#5_positions/15_actions::lem::split). The local normal restriction is found by comparing the action on $M_1$ with the listed image of $E$. Take simultaneous kernels on the disjoint union of the quotient domains. Obtain $D_i$ by the Sylow computation there in the indicated kernel.

   Two simple projections belong to one diagonal exactly when their pair image is the graph of an isomorphism rather than the full product, by [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals). List these pair images and use the graphs for the identifications. Find the detecting summands by decomposing the semisimple restrictions and testing the component generators. The models use [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models). All lists use individual domains or pairs of them. The final epimorphism and its lifts use generator maps, without listing its product target. This proves the cost and includes the empty large product. $\blacksquare$
