---
namespace: 11_bounds/2_linear
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../3_algebra/1_fields.md
  - ../4_tables/4_match.md
---

# Faithful requests for a linear image

A small logarithm of the group order need not give a small degree in the input presentation. We will replace the group by a sequence of faithful permutation images. The expensive case is a faithful irreducible linear image of dimension $m$. A quadratic dependence on $m$ suffices. This allows a direct order estimate for its nonabelian layers.

## Measuring what is passed on

<a id="11_bounds/2_linear::def::faithful_request"></a>`def::faithful_request` << [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Definition (A faithful request).**
A faithful request of degree $v$ is an internal intersection in a group $A\le S_v$ belonging to $\widehat\Gamma_d$, with the two cosets in this same action. Send the permutations of the ambient generators, both subgroup lists and the representatives. By [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) this takes $O((v+2)^3\log(v+2))$ bits in addition to the shared parameter $d$. The caller keeps all older maps, lifts and kernels. On return it restores the full preimage by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). In this module and the next, write $\sigma=\mathfrak s(d,N)$ for the short scale of the input.

---

<a id="11_bounds/2_linear::lem::actions"></a>`lem::actions` << [def::faithful_request](#11_bounds/2_linear::def::faithful_request), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (Two conversions to faithful requests).**
The following operations use $(\mathfrak q_d N)^{O(1)}$ local work.

1. **A string.** In a supplied action of a group in $\widehat\Gamma_d$ on $t$ points, binary string transport takes $(d+t+2)^{O(1)}$ faithful requests, each of degree at most $(1+t)\sigma^{O(1)}$.
2. **A diagonal.** In a faithfully presented $A\in\widehat\Gamma_d$ of degree $t$, testing a correlated pair coset in $A^2$ for equality of its entries takes one faithful request of degree $2t$.

**Proof.**

1. **A string.** Pass to the actual permutation image on the $t$ points. For equal colors put all maps taking the source point to the target point in the entry, and leave other entries empty. Use orbit computations and point stabilizers. This is the string table of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). For $t=0$ return the full group. Otherwise apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) to the image. A request in a section of $(A\times Z)\wr W$ lifts by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) to an intersection on the wreath product, where here $A$ is the permutation image. Use $q$ disjoint copies of the $t$ points, the faithful domain of $Z$, and one extra point per copy to detect the outer permutation. The degree is
   $$
             q(t+\deg Z+1)\le (1+t)\sigma^{O(1)}
   $$
   by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). Restore the answer to every section and finally to the original group with its kernel on the points.

2. **A diagonal.** Intersect the pair coset with $\Delta(A)$ inside $A^2$ acting on two disjoint copies of the faithful domain. This realizes a linear degree cost. Encoding equality instead by a diagonal subset of the Cartesian square would give $t^2$ points. All actual images and products here inherit the class condition by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). $\blacksquare$

---

<a id="11_bounds/2_linear::lem::layers"></a>`lem::layers` << [def::faithful_request](#11_bounds/2_linear::def::faithful_request), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (Discrepancies in permuted kernel factors).**
In a presented group let the candidates form a paired coset in a subgroup of the square, with known coordinate maps to a common overgroup. Suppose the two entries agree there modulo a normal subgroup $J^h$ with known projections. Conjugation permutes its factors by isomorphisms. The candidate subgroup belongs to $\widehat\Gamma_d$.

1. **Listed factors.** If $J$ is listed, equality of the two images is one binary string problem on $h|J|$ points.
2. **Cyclic factors.** If $J$ is cyclic with all prime divisors at most $d$, equality takes at most $\log|J|$ binary string tests on at most $hd$ points each.

These tests return the entire paired answer. All preparations are polynomial in the given data and the indicated domains.

**Proof.**

1. **Listed factors.** Write $(a,b)$ for a pair in the common coordinates. All pairs agreeing modulo the product form a subgroup, so it contains the representative and the homogeneous subgroup of the current coset. On $J^h$ use the right action
   $$
            z\longmapsto a^{-1}z b=z^a(a^{-1}b).
   $$
   For $e=a^{-1}b$ its action on the disjoint union of copies of $J$ sends $(i,t)$ to $(i^a,t^a e_{i^a})$. These permutations compose since applying $(c,f)$ afterwards gives $(ac)^{-1}z(bf)$ on tuples. When $J=1$ no test is needed. Otherwise the permutation of nontrivial factors is determined by conjugation. Preserving the subset of identity points is exactly $e=1$.

   Pull the identity subset back by the coset representative and compare under the actual homogeneous subgroup by [actions](#11_bounds/2_linear::lem::actions). Reattach the representative on the right. The surrounding product can supply coordinates even if the candidates realize only some tuples. Only the actual permutation image of the subgroup is used for string transport.

2. **Cyclic factors.** If a prime $\ell$ divides $|J|$, replace each factor by its quotient by the characteristic subgroup $J_1=\langle x^\ell:x\in J\rangle$ of $\ell$-th powers. The quotient has order $\ell$ and part 1 applies to these coordinates. The remaining pairs agree modulo $J_1^h$, so repeat there. Power the given generators and use [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) for quotient operations. Trial division through $d$ finds a suitable prime. Each step at least halves the order of a single factor. $\blacksquare$

---

## A local calculation on one summand

<a id="11_bounds/2_linear::lem::central"></a>`lem::central` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/5_compact::def::compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact)

**Lemma (A cyclic subgroup and a small action).**
Let $J\in\widehat\Gamma_d$ be a permutation quotient acting faithfully and irreducibly on an $\mathbb F_p$-space $U$ of dimension $u\ge1$, with $p\le d$. One can find one of the following.

- **Splitting.** A decomposition into at least two nonzero direct summands permuted transitively by $J$, each irreducible under its stabilizer.
- **Small action.** Normal subgroups $A\le C$ of $J$, with $A$ cyclic, $|C/A|\le u^2$, and a permutation action of $J$ with kernel $C$ and degree at most
   $$
              u+u^2+3d(\log d)u^2\log p+1 .
   $$

The calculation costs $(\mathfrak q_d N)^{O(1)}$ and uses no general intersection request.

**Proof.**

1. **An abelian normal subgroup.** Start with $A=1$. Whenever $A$ increases, decompose the restriction to $A$ by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). It is semisimple since the $J$-translates of a simple $A$-submodule span $U$. If the restriction is not homogeneous, take its isotypic components. They are permuted transitively by irreducibility. A proper nonzero submodule of one under its stabilizer could be transported to every component independently of transporter choice. The sum would be a proper nonzero $J$-submodule. This gives the required splitting.

   Otherwise $\mathbb E=\mathbb F_p[A]$ in $\operatorname{End}(U)$ is a field. A commutative algebra on a simple module acts through a field, and all the constituents are copies of that same module. Thus $A$ embeds in $\mathbb E^\times$ and is cyclic. Put $D=C_J(A)$. The action of $J$ on $\mathbb E$ by conjugation has kernel $D$, giving
   $$
                  [J:D]\le[\mathbb E:\mathbb F_p]\le u .
   $$

2. **Choosing layers.** With $A$ fixed, successively choose a minimal normal subgroup $B_i/A$ of $J/A$ inside
   $$
                  C_D(B_1\cdots B_{i-1})/A
   $$
   while this quotient is nontrivial. This is the image of a centralizer computed **before** quotienting. It is normal in $J/A$, and the preimage $B_i$ centralizes $A$ and every earlier $B_j$. Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). If $B_i$ is abelian, enlarge $A$ to $B_i$ and restart. Otherwise $Z(B_i)=A$ since its image is a proper $J/A$-normal subgroup of the chosen minimal normal subgroup.

   In the latter case the available centralizer strictly decreases. Moreover $B_i\cap(B_1\cdots B_{i-1})\le Z(B_i)$ since the earlier product centralizes $B_i$. Thus at termination the product of all $B_i/A$ is direct in $D/A$ and $C_D(B_1\cdots B_k)=A$. This also holds for no layers when $D=A$. Each restart increases $A$ and each strict change has index at least two. There are $O((1+\log|J|)^2)$ selections and tests.

3. **Orders of the layers.** For an elementary abelian layer the commutator defines a nondegenerate pairing on $B_i/A$ with values in $A$, since the center of $B_i$ is $A$. On the product of all elementary layers the pairing is the product pairing with no cross terms. It is still nondegenerate, as one may test against elements of each separate layer.

   Take one matrix representative of each element of this product of quotients. These matrices lie in $\operatorname{End}_{\mathbb E}(U)$ because their lifts centralize $A$. Conjugation by the lifts acts on each representative by its commutator character with values in $A\le\mathbb E^\times$. Distinct representatives have distinct characters by nondegeneracy. They are linearly independent over $\mathbb E$. Indeed conjugate a shortest dependence by an element distinguishing two characters and subtract a scalar multiple of the original dependence to cancel just one of those terms. Hence
   $$
             \prod_{i:\,B_i/A\ \mathrm{elementary}}|B_i/A|
                           \le(\dim_{\mathbb E}U)^2\le u^2 .
   $$
   For the nonabelian layers $B_i/A=T_i^{a_i}$, the direct product and faithfulness give the simpler estimate
   $$
               \sum_i a_i\le\log |J|
                     \le\log|\operatorname{GL}_u(p)|\le u^2\log p ,
   $$
   with this sum taken only over the nonabelian layers. This estimate does not require any information about constituents of the product of the $B_i$.

4. **Kernel of the action.** Let $J$ act by right multiplication on the cosets $Dh$, with kernel $D$ by normality. For conjugation on the quotients use the elements of each elementary quotient and $a_i$ copies of $Y(T_i)$ for each nonabelian one, as in [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Conjugation permutes the simple factors, and the compact domains detect both the permutation and the individual maps. The sum of the orders of the elementary quotients is bounded by their product when nonempty. Part 3 gives the asserted degree after allowing one extra point.

   Let $C$ be the kernel. Then $A\le C\le D$. For $g\in C$ and $b\in B_i$ the element $b^{-1}b^g$ is in $A$. It is multiplicative in $b$ by centrality of $A$ in $B_i$, trivial on $A$, and multiplicative in $g$ since $C$ fixes $A$ pointwise. Together these maps give
   $$
                   C/A\hookrightarrow\prod_i\operatorname{Hom}(B_i/A,A)
   $$
   since their common kernel in $C$ is the final centralizer $A$. Perfect layers contribute only the trivial map. On an elementary quotient of order $l^a$ a homomorphism to the cyclic $A$ has at most $l$ choices per basis vector. Hence $|C/A|\le u^2$.

   Compute the kernel by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). Only the small elementary quotients and $C/A$ need to be listed for these comparisons. The simple-factor identifications and compact domains use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) and [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). All operations act on the given covers or their sections with $p$ charged by value. $\blacksquare$

---

## Returning to the whole linear image

<a id="11_bounds/2_linear::lem::irreducible"></a>`lem::irreducible` << [def::faithful_request](#11_bounds/2_linear::def::faithful_request), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (Short requests over an irreducible group).**
Let $\Lambda\in\widehat\Gamma_d$ be a permutation quotient with a faithful irreducible representation of dimension $m\ge1$ over $\mathbb F_p$, $p\le d$. A short request over $\Lambda$ reduces to $(d+m+2)^{O(1)}$ faithful requests of degree at most
$$
                        (1+m)^2\sigma^{O(1)}
$$
and $(\mathfrak q_d N)^{O(1)}$ local work. Here $N$ includes the request and the representation.

**Proof.**

1. **Decompose.** Start with one summand. Apply [central](#11_bounds/2_linear::lem::central) to the actual image of the stabilizer on a representative summand. If given a decomposition, transport it to every summand. A different transporter differs by an element permuting the smaller summands. The stabilizer of a smaller summand preserves its parent, since distinct parents have trivial intersection. By the splitting assertion it acts irreducibly on the smaller summand. Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) to present each actual matrix image by dividing the permutation cover by its linear kernel. Each split at least halves the dimension under consideration.

   At termination take the $b$ summands of dimension $u$, so $bu=m$. Let $J$ be the final stabilizer image and $r_j$ send the first summand to the $j$-th, with $r_1=1$. The transition of $g$ at $j$ is the induced matrix of $r_j g r_{j^g}^{-1}$ on the first summand. The intermediate transporters cancel under multiplication and the kernel fixes the direct sum pointwise. This embeds $\Lambda$ in $J\wr S_b$. Only actual images are used as groups in the requests, even when $b>d$.

2. **Keep all agreeing pairs.** Take full preimages of the request in $(\Lambda\times Z)\wr W$ by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Represent each of the $q$ base coordinates by $b$ summands with their transitions and a separate $Z$ action. Let $A\le C$ be the subgroups for the small action of $J$ from [central](#11_bounds/2_linear::lem::central). First compare the permutation images using the faithful $Z$ domains, the outer and summand labels and the actions of $J/C$. The degree is at most
   $$
      q\bigl(1+\deg Z+b+
                 b(u+u^2+3d(\log d)u^2\log p+1)\bigr)
                      \le (1+m)^2\sigma^{O(1)} .
   $$
   This is one faithful intersection in the actual image. By [agreement](../2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement) it returns the whole paired coset with that agreement, including both kernels.

3. **Remove the discrepancy.** The retained pairs have the same outer permutation, summand permutations and $Z$-coordinates. Their discrepancy is in $C^{bq}$ in the containing wreath product. First impose agreement modulo $A^{bq}$ using [layers](#11_bounds/2_linear::lem::layers) on the listed copies of $C/A$. Then impose equality on the cyclic copies of $A$. All prime divisors of $|A|$ are at most $d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). The containing product supplies independent coordinates, while the candidate pairs throughout lie in the original correlated coset. Project the equal pairs to either entry and return to the section.

   The two string domains have sizes at most $bqu^2$ and $bqd$, respectively. Since $bu^2\le m^2$, [actions](#11_bounds/2_linear::lem::actions) gives the asserted degree bound for all faithful requests. Their number is polynomial in $d+m+2$ since $q\le(d+2)^{O(1)}$ and $\log|A|\le u^2\log p$. Never enumerate the full $S_b$. Compute the coordinate transitions on generators and current representatives by the explicit summand action. Compression on the original covers and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) give the local work bound. $\blacksquare$
