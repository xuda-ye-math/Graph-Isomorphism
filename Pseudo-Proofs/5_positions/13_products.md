---
namespace: 5_positions/13_products
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../3_algebra/3_models.md
  - 6_components.md
  - 7_movement.md
  - 8_supplement.md
  - 9_named.md
  - 10_kernels.md
  - 12_tree.md
---

# Changing the product in the defining characteristic

In this section all listed positions are active and the passive permutation group is solvable. We let the current subgroup alone carry the projective action. A new product will have a map onto a quotient of a subgroup of the current group. It is important to keep the kernel of this map when recovering the solution.

<a id="5_positions/13_products::def::change"></a>`def::change` << [5_positions/12_tree::def::gap](12_tree.md#5_positions/12_tree::def::gap), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [3_algebra/3_models::def::classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical)

**Definition (Parameters for one change).**
Let $J$ be a residual group with the gap of [gap](12_tree.md#5_positions/12_tree::def::gap). At each active position use a matrix representation with central kernel
$$
      \eta_i:G_i\longrightarrow\operatorname{GL}_{n_i}(Q_i),
                   \qquad Q_i\text{ a power of }p .
$$
Let $P$ be the only passive group, solvable. Use $\mathfrak r_0,t$ as in [tree](12_tree.md#5_positions/12_tree::def::tree). For this calculation put
$$
 \begin{aligned}
       w_i&=n_i\lceil\log Q_i\rceil,\qquad W=\sum_i w_i,\qquad
       U=\sum_i n_i^2\log Q_i,\qquad \lambda=\log(\mathfrak r_0+2).
 \end{aligned}
$$
Thus $U\le\mathfrak r_0 W$. Every perfect subgroup projects trivially to $P$. The common kernel of the active matrix actions has solvable intersection with $J$, since it embeds in $P$ times an abelian group.

---

<a id="5_positions/13_products::lem::socle"></a>`lem::socle` << [def::change](#5_positions/13_products::def::change), [5_positions/6_components::def::rank](6_components.md#5_positions/6_components::def::rank), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (The simple coordinates to retain).**
Write $R=\operatorname{Rad}(J)$ and $\prod_{j=1}^k T_j=\operatorname{Soc}(J/R)$ for the product of the minimal normal subgroups, decomposed into simple coordinates. Write $L$ for its preimage. Then
$$
 \begin{aligned}
     k &\le C W\lambda/t,\qquad
        \sum_j \log|T_j|\le C U/t,\\
     \sum_j\log\mu(T_j)&\le C W,\qquad \log\mu(T_j)\le \mathfrak r_0,\qquad
     \log[J:L]\le C W\lambda^2/t .
 \end{aligned}
$$
One can retain some nonalternating coordinates with $\mu(T_j)>(\mathfrak r_0+2)^{16}$ and a large classical model for each, paying total log order $O(W(1+\lambda^3/t))$ for all discarded coordinates.

**Proof.**

1. **Using the gap.** Apply [simultaneous](7_movement.md#5_positions/7_movement::thm::simultaneous) to $L\to\prod_j T_j$ and use the same groups in all matrix actions. Each is perfect, projects nontrivially and must have total movement greater than $4t$. Sum the unweighted and weighted estimates over all positions to obtain
   $$
        4tk\le28\sum_i n_i\log n_i,\qquad
        4t\sum_j\log|T_j|\le C_1 U .
   $$
   This proves the first line.

2. **The least indices.** On each $L$-composition factor $X$ of a matrix space take the image of its action kernel in $\prod_jT_j$. This is a normal subproduct. For every $j$ some such image misses $T_j$. Otherwise the common kernel would project onto $T_j$ by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images), although its image in all matrices is unitriangular along the respective series and the common matrix kernel is solvable.

   For one constituent the coordinates missed by its kernel form a simultaneous quotient of its irreducible image. If there are $k_X>0$ of them, [field_rank](6_components.md#5_positions/6_components::thm::field_rank) gives
   $$
      \sum_{j\ {\rm missed}}\log\mu(T_j)
             \le C_2 k_X 2^{-c k_X}(\dim X)\log Q_i .
   $$
   Add over the composition series. For the individual bound apply [degree](6_components.md#5_positions/6_components::lem::degree) on the vectors of a detecting constituent, giving $\log\mu(T_j)\le n_i\log Q_i$.

3. **The group above the socle.** The argument of [upper_action](8_supplement.md#5_positions/8_supplement::lem::upper_action) applies with a solvable common matrix kernel. In particular the preimage of an entire $J$-orbit of simple coordinates maps onto their product through one matrix image of $L$. Indeed the kernel on each whole position is normal in $J$ and the intersection of these kernels is solvable.

   The sum of log orders in that orbit is at most $\mathfrak r_0^2$. Thus permuting all coordinates costs at most $2k\log\mathfrak r_0$ in log order. The kernel of the permutation action modulo the socle embeds in the product of the outer groups by the trivial centralizer of the socle. Each has order at most $3\log\mu(T_j)$ by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). This bounds the full index $[J:L]$, including its solvable part.

4. **Discarding coordinates.** For $T_j=A_a$ use the rank argument of [alternating](7_movement.md#5_positions/7_movement::lem::alternating) on a detecting position to obtain $a\le63\mathfrak r_0$. A count just of $k$ would not suffice to pay for $a!$. Instead in the proof of [simultaneous](7_movement.md#5_positions/7_movement::thm::simultaneous) keep **all** the lifts of the disjoint five-letter blocks for each alternating coordinate. On a constituent of dimension $e$ at most $7\log e$ of all blocks are active. The proof of the unweighted bound thus gives
   $$
             4t\sum_{j:T_j=A_a}\lfloor a/5\rfloor
                    \le28\sum_i n_i\log n_i .
   $$
   These coordinates cost $O(W\lambda^2/t)$ in total log order since $a\le9\lfloor a/5\rfloor$.

   For every other simple group [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models) and [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic) give $\log|T|\le C_3\log^2\mu(T)$. Discarding those below or at the index cutoff costs $O(k\lambda^2)$. Use [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models) on the rest and discard those for which it certifies $\log|T|=O(\log\mu(T))$ instead of producing a model. Their total is $O(W)$ by step 2. All searches here use tables of order at most $2^{\mathfrak r_0^2}$. For a nonalternating table one computes the least index by the four-generator search of [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). $\blacksquare$

---

## The solvable part in a large perfect image

<a id="5_positions/13_products::lem::central"></a>`lem::central` << [def::change](#5_positions/13_products::def::change), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (A simple quotient with large least index).**
Let $F$ be perfect with solvable normal subgroup $N$ and $F/N=T$ simple nonabelian. On an absolutely simple module of dimension $a$ with $\mu(T)>a^2$, $N$ acts by scalars.

**Proof.**

1. **The abelian case inside the image.** Every nontrivial image of $F$ has $T$ as a quotient. Indeed a proper normal kernel mapping onto $T$ would leave a solvable perfect quotient. Thus every permutation action on at most $a^2$ points is trivial by [degree](6_components.md#5_positions/6_components::lem::degree). Work in the matrix image, denoted $B$, with solvable normal image $R$ of $N$. Unless $B=1$, $B/R\simeq T$. An abelian normal subgroup of $B$ acts semisimply by the translate argument of [geometric](6_components.md#5_positions/6_components::lem::geometric). Its isotypic summands over the closure number at most $a$ and cannot be permuted nontrivially. It therefore acts by scalars.

2. **A minimal layer.** The scalar subgroup $Z$ of $B$ lies in $R$ by centerlessness of $T$. If $R>Z$, take a minimal normal subgroup $U/Z$ of $B/Z$ inside $R/Z$. It is elementary abelian, and $Z(U)=Z$ by the preceding abelian assertion.

   The nondegenerate commutator pairing gives $|U/Z|\le a^2$ by the independent-matrix argument of [geometric](6_components.md#5_positions/6_components::lem::geometric). Thus $B$ acts trivially on $U/Z$. For any $u\in U$ the commutator with $u$ now maps the perfect $B$ homomorphically to $Z$ and vanishes. This makes $U$ central, contradicting $Z(U)=Z$. $\blacksquare$

---

<a id="5_positions/13_products::lem::cross"></a>`lem::cross` << [def::change](#5_positions/13_products::def::change), [3_algebra/3_models::def::classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical)

**Lemma (Testing the model characteristic).**
Let a simple group $T$ have the large classical model of natural dimension $h$ and field size $Q$ of [classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical). If $T$ has a faithful linear representation in dimension $a$ over a field of different characteristic, then $h\log Q=O(\log(a+2))$.

**Proof.**
Use the first-row subgroup from [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic). Over an algebraic closure its matrices are simultaneously diagonalizable, since their orders are prime to the representation characteristic. A nontrivial additive character of the field with parameter $q$ exists there by using a prime-order root of unity and a nonzero prime-field functional. As in the proof of [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic) all nonzero characters of the row subgroup form one orbit. Faithfulness forces one and hence all of them to occur. Thus $q^{j-1}-1\le a$ with $j-1\ge h/4$ and $Q\le q^2$. $\blacksquare$

---

<a id="5_positions/13_products::lem::commuting"></a>`lem::commuting` << [def::change](#5_positions/13_products::def::change), [5_positions/10_kernels::def::image](10_kernels.md#5_positions/10_kernels::def::image)

**Lemma (Commuting components after a normal $p$-group).**
For each retained coordinate in [socle](#5_positions/13_products::lem::socle) take $F_j$ to be the terminal derived group of its pure preimage in $L$. Then $F_j$ is perfect, maps onto $T_j$ and satisfies $[F_j,R]$ a normal $p$-subgroup of $L$. Also $T_j$ has a faithful ordinary representation in characteristic $p$ of dimension at most $\mathfrak r_0^2$.

**Proof.**

1. **Action on the constituents.** The pure preimage is normal in $L$ and maps onto a perfect group, giving the first assertions about $F_j$. On every simple layer for $L$ in an active matrix space extend to the algebraic closure. This gives a semisimple module by [linear_rank](6_components.md#5_positions/6_components::thm::linear_rank) and its proof. Restrict to $F_j$, a normal subgroup, so the restriction is again semisimple. On each of its simple constituents [central](#5_positions/13_products::lem::central) applies to the solvable kernel $F_j\cap R$ since $\mu(T_j)>\mathfrak r_0^2$. The kernel therefore acts centrally on this restriction.

   For $r\in R$ commutation with $r$ on $F_j$ has values in $F_j\cap R$. On the restricted layer those values centralize the image of $F_j$, so commutation defines a homomorphism to an abelian group of block scalars. It vanishes by perfection. This argument uses that $r$ normalizes $F_j$. It does not require $r$ to preserve every simple summand individually.

2. **The full kernel.** Put $D_j=[F_j,R]$. Its image on each active position is unitriangular along the original $L$-series and hence a $p$-group. It projects trivially to $P$. The common matrix kernel in $D_j$ is central in $J$ by the central slot kernels and trivial passive projection.

   A Sylow $p$-subgroup $D'_j$ of $D_j$ together with this central kernel fills $D_j$. Hence $D'_j$ is unique and normal in $L$. Modulo $D'_j$ the commutators of $F_j$ with each $r\in R$ are central. They vanish again by perfection, giving $D_j=D'_j$.

3. **A detecting constituent.** Some simple constituent in step 1 has nontrivial $F_j$-image. Otherwise all its matrix images would be solvable and its passive projection trivial, forcing the perfect group itself to be trivial. The nontrivial image is perfect with scalar kernel over $T_j$ by [central](#5_positions/13_products::lem::central), so has center exactly that kernel. Conjugation on the linear span of its matrices gives a faithful representation of $T_j$ of dimension at most $\mathfrak r_0^2$. This representation is used only for the estimate. $\blacksquare$

---

## A new list of positions

<a id="5_positions/13_products::thm::product_change"></a>`thm::product_change` << [def::change](#5_positions/13_products::def::change), [5_positions/10_kernels::def::image](10_kernels.md#5_positions/10_kernels::def::image)

**Theorem (One change with solvable passive group).**
Under [change](#5_positions/13_products::def::change) one can pass to a subgroup $B$ of $J$, a normal $p$-subgroup $D$ of $B$, and a surjection
$$
                  \alpha:R\times\prod_j G'_j\longrightarrow B/D,
       \qquad \log[J:B]=O\bigl(W(1+\lambda^3/t)\bigr).
$$
The group $R$ is solvable on the current domains. Each new $G'_j$ maps onto a nonalternating simple section $T_j$ of $J$ with central kernel, and has a matrix representation of degree $h_j$ over a field of size $Q'_j$ in characteristic $p$ with central kernel. Put $w'_j=h_j\lceil\log Q'_j\rceil$. Then
$$
  \begin{aligned}
     \log|T_j|&\le h_j^2\log Q'_j\le64\log|T_j|,\qquad
         w'_j=O(\log\mu(T_j)),\\
     \log|G'_j|&=O(\log|T_j|),\qquad
         \log\max_{g\in G'_j}|g|=O(w'_j),\\
     W'=\sum_j w'_j&=O(W),\qquad
         U'=\sum_j h_j^2\log Q'_j=O(U/t).
  \end{aligned}
$$
A new common width and log position bound $\mathfrak r'_0=O(\mathfrak r_0)$ suffices. Construction before enumerating cosets costs $2^{O(\mathfrak r_0^2)}N^{O(1)}$. In each right coset one cyclic comparison of prime dimension $m$ reduces to such comparisons on subgroups of the new product with total prime dimension at most $m$.

**Proof.**

1. **Selection.** Use [socle](#5_positions/13_products::lem::socle). For a retained model in characteristic different from $p$, [commuting](#5_positions/13_products::lem::commuting) and [cross](#5_positions/13_products::lem::cross) give $h\log Q=O(\lambda)$ and hence $\log|T|=O(\lambda^2)$. Discard all such factors. This costs a further $O(k\lambda^2)=O(W\lambda^3/t)$ in log order. Take $B$ to be the preimage of the remaining subproduct in $L$. The discarded factors, together with the index of $L$, give the displayed bound.

2. **The central product.** Take $D=\prod_j [F_j,R]$ for the remaining coordinates. This is a normal $p$-subgroup of $L$ contained in $R$ by [commuting](#5_positions/13_products::lem::commuting). In $B/D$ the image $Q_j^*$ of $F_j$ commutes with $R/D$. Its kernel over $T_j$ is therefore central and equals its center. It is a perfect central cover. Distinct $Q_j^*$ commute since their commutators belong to their intersection by normality and are central there in each factor. Commuting with a fixed element of the other group gives an abelian-valued homomorphism on a perfect group. The $Q_j^*$ together with $R/D$ generate $B/D$ since their images cover $B/R$.

3. **The paired groups.** Let $\widetilde T_j\le\operatorname{GL}_{h_j}(Q'_j)$ be the model of [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models). Form
   $$
                 G'_j=Q_j^*\times_{T_j}\widetilde T_j
                      =\{(a,b): a,b\text{ have equal image in }T_j\}.
   $$
   Both projections are onto with central kernels. Use projection to the second factor for the matrix action, and multiplication of the first projections with the quotient map from $R$ for $\alpha$. The latter is a homomorphism by step 2, including when the images share central elements.

   The center of $Q_j^*$ has order at most the Schur multiplier order of $T_j$. For the large classical models [NS](../references.md#references::ref::NS) bounds it by $O(h_j+1)$. Indeed away from the two linear series it is bounded by an absolute constant, and in the linear and unitary series the bound is the rank plus one apart from finitely many exceptions. Consequently
   $$
              |G'_j|=|Z(Q_j^*)|\,|\widetilde T_j|,\qquad
              |g|\le |Z(Q_j^*)|(Q'_j)^{h_j}\quad(g\in G'_j).
   $$
   The latter estimate uses that powers of one invertible matrix lie in its unital algebra of dimension at most $h_j$ by Cayley–Hamilton. Thus the log maximum element order is $O(w'_j)$ even if the log group order is much larger. The remaining individual and sum bounds follow from [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic) and [socle](#5_positions/13_products::lem::socle). The new count of positions is at most $k=O(W\lambda/t)$ and $W\le s\mathfrak r_0$, giving the log count assertion. An empty product is allowed.

4. **Using the new group.** For a coset $Bb$ move the target back by $b^{-1}$. The actual action is on $B$. To make the two maps explicit one can use the group
   $$
       \{(a,g)\in B\times(R\times\prod_j G'_j): aD=\alpha(g)\}.
   $$
   Its first projection is onto, so supplies the action by pullback. Its second is onto with kernel $D\times1$. Equivalently apply [kernel](10_kernels.md#5_positions/10_kernels::thm::kernel) on $B$ with $\pi:B\to B/D$ and $M=1$. Inflate each resulting image call to its full preimage under $\alpha$. These are comparisons of [named](9_named.md#5_positions/9_named::def::named) on actual subgroups of the new product. They have total prime dimension at most $m$. Project their answers, restore the full kernels in the original problem and finally merge over the cosets. No extension of the old module action was used.

5. **Construction.** Compute radicals, socle coordinates and their projections by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Orders at most $2^{\mathfrak r_0^2}$ permit listing the individual simple groups, testing alternating types, evaluating identifications and finding the models by [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models). Use derived series and normal closure of generator commutators for $F_j,D$.

   The individual perfect covers are listable by step 3. The paired groups and maps use pairs of those lists. In a full preimage take lifts of generators and include the kernel by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). The passive $R$ has its faithful domain by restriction. All these operations are polynomial in the data and the stated list bound. Enumerating the right cosets of $B$ then costs polynomial work in these same quantities per coset. $\blacksquare$
