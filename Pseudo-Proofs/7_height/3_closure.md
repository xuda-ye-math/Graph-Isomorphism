---
namespace: 7_height/3_closure
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../1_groups/3_services.md
  - ../1_groups/4_mass.md
  - ../2_algebra/1_fields.md
  - 1_prices.md
  - 2_linear.md
---

# Closure and computation of characteristic layers

We now prove closure at the next level. Once closure is established, the residual gives both a characteristic witness and a way to compute the entire filtration.

## Completing the induction

<a id="7_height/3_closure::lem::sections"></a>`lem::sections` << [7_height/1_prices::def::height_data](1_prices.md#7_height/1_prices::def::height_data), [7_height/1_prices::def::induction](1_prices.md#7_height/1_prices::def::induction), [7_height/2_linear::def::large](2_linear.md#7_height/2_linear::def::large)

**Lemma (Closure at the next level).**
Under $\mathcal I(j)$ the class $\mathcal C_j$ is closed under sections and finite direct products.

**Proof.**

1. **Quotients and products.** Take a witness $F=Z\times\prod_T F_T$ for $P\in\mathcal C_j$. A normal subgroup of $F$ is a subgroup of $Z$ times a product of simple coordinates. In fact any nontrivial simple projection gives the entire corresponding factor by commutation with that factor. For a quotient of $P$ use the image of $F$. Surviving simple factors come in full orbits, and their required actions are sections of the previous actions. For products take products of the witnesses. The actions at the lower levels satisfy the definition by $\mathcal I(j)$.

2. **Subgroup construction.** Let $A\le P$ and $R=A\cap F$. The group $A/R$ is in $\mathcal C_{j-1}$. In each $F_T$ the coordinates where the projection of $R$ is trivial, nontrivial proper, or full are invariant as three sets under $A$. We construct maps on the nontrivial proper coordinates. Each image will have height at most $j-1$.

   The distinction is between the permutation of the coordinates and the automorphisms within them. If a collection of coordinates is invariant, record the action on the collection as a whole. Only in the kernel of its position permutation can we speak of individual automorphisms on fixed coordinates. In that kernel each automorphism stabilizes the corresponding projection of $R$, since $R\trianglelefteq A$.

   - **Type I.** For type I take the full conjugation action on these coordinates. Its image modulo the inner product has height at most $j-\omega(T)$ by the witness condition on $P$. Over that image the kernel embeds into a product of normalizers in $T$ of the individual projections of $R$. Each normalizer is proper by simplicity and by [size](../1_groups/4_mass.md#1_groups/4_mass::lem::size) has integral mass at most $\tau_0(T)-1=\omega(T)-1$.
   - **Nonalternating type II.** For nonalternating type II use the same full conjugation action. The position image has height at most $j-\omega(T)$. The kernel embeds into the product of the normalizers in $\operatorname{Aut}(T)$ of the proper nontrivial projections. None contains $T$, so the individual heights are at most $\omega(T)-1$ by [proper_nonalt](2_linear.md#7_height/2_linear::lem::proper_nonalt).
   - **Alternating type II.** For alternating type II write $T=A_t$ and let $U$ be a nontrivial proper projection of $R$. Its normalizer $B$ in $S_t$ acts on the letters by [outer](../1_groups/2_sections.md#1_groups/2_sections::lem::outer). If $B$ has no large support at threshold $\lambda$, retain the full action. Its height is at most $\omega(T)-1$ by [proper_alt](2_linear.md#7_height/2_linear::lem::proper_alt).

     If $B$ has maximal large support $X$ and $U$ has none, then $A_X$ is normal in $B$ by [maximal](2_linear.md#7_height/2_linear::lem::maximal). Hence $U\cap A_X$ is normal in $A_X$ and trivial. Thus $[U,A_X]=1$, and $U$ acts only on the complement. Retain just that complement action. If $U$ itself has maximal large support $X$, retain the action on the complement and the sign on $X$. In the latter two cases the individual heights are at most $\omega(T)-1$ by [crossing](1_prices.md#7_height/1_prices::lem::crossing) and the small-degree integral mass bound.

     More explicitly, $U\trianglelefteq B$. If only $B$ has the large support $X$, then $[U,A_X]\le U\cap A_X=1$. A permutation commuting with all three-cycles on $X$ fixes every letter of $X$, as it preserves the supports of all those cycles. Hence the complement action is faithful on $U$.

     If $U$ has a large support, $B$ preserves the maximal support of $U$ by normalizing $U$. An element of $U$ in the kernel of the retained data then acts trivially off $X$ and evenly on $X$, so lies in $A_X$.

     In either case the complement has size $s<(1-\lambda)t$. For $s\ge5$ the bound on the symmetric group there is $1+\omega(A_s)\le\omega(A_t)-2$ by [crossing](1_prices.md#7_height/1_prices::lem::crossing). For $s<5$ its integral mass is bounded by $\log(4!)$, below the same allowance. A sign costs at most one additional abelian layer. This leaves the claimed $\omega(A_t)-1$ bound even with the sign.

     Retain the full position permutation on the indicated coordinates in all three cases. Its height is at most $j-\omega(T)$. The sets of supports are carried to one another by the group. Fix orderings of their letters so that the signs of bijections multiply on composition. Therefore the retained data are homomorphisms.

   All kernel and position or outer bounds add to at most $j-1$ and use only the previous range. Let $F'$ be the intersection of $R$ with the kernels of these maps. The quotient $A/F'$ embeds in the product of $A/R$ and the retained images, so has height at most $j-1$.

   To verify the simultaneous bound, let $U_T$ be one retained image for source type $T$. The part charged as a permutation or as an outer action is an image of a subgroup of the action in the original witness. It has height at most $j-\omega(T)$. Its kernel embeds in the product of the individual groups just bounded. Hence $h(U_T)\le(j-\omega(T))+(\omega(T)-1)=j-1$. For several retained images take their product, with height at most the maximum by the earlier induction levels. The kernel of the simultaneous map from $A$ to this product and $A/R$ is exactly $F'$.

3. **Structure of the new witness.** The projections of $F'$ in the old simple coordinates are now trivial, full, or equal to $A_X$ on a maximal large support. Indeed they are normal in the corresponding projections of $R$, and in the last possibility they are contained in $A_X$ and normalized by it. In the case where only $B$ had a large support the complement already detected the projection of $R$ faithfully. By [diagonals](../1_groups/2_sections.md#1_groups/2_sections::lem::diagonals), $F'$ is a direct product of simple diagonals and an abelian subgroup.

   In particular, an old full projection can shrink to the trivial projection, since the kernels used to define $F'$ can couple different coordinates. Its new image is normal in the old simple group and has only those two possibilities. On a retained large support the same argument uses normality under the simple $A_X$. After removing trivial projections one has a subdirect product of these simple images and the abelian projection. This is exactly the setting of [diagonals](../1_groups/2_sections.md#1_groups/2_sections::lem::diagonals).

4. **Inherited actions.** For each new simple type $S$ and source type $T$ we have $\omega(S)\le\omega(T)$. The permutation of new diagonal factors is already determined by the old coordinate permutations, because a diagonal has a fixed set of contributing coordinates. When $T=S$ is type I a kernel acting by inner automorphisms at each source coordinate acts by inner automorphisms on the diagonal, as seen through any coordinate.

   If a type I $S$ comes from an alternating type II $T$, then $S=A_X$ on a proper support. By [crossing](1_prices.md#7_height/1_prices::lem::crossing) there is a gap $\omega(T)\ge\omega(S)+3$. Record the signs on the corresponding supports together with the source position permutations. For a fixed ordering on each support, the sign of a transition is the sign of the corresponding bijection in these orderings. The intermediate ordering cancels on composition. The kernel of the position action in these additional data is abelian. Thus they cost at most $j-\omega(T)+1\le j-\omega(S)$.

   To include diagonals involving several source types, take the product of the required data for those types. A permutation fixing every contributing coordinate fixes its set of diagonal blocks. If $S$ has type I, a kernel element acts by an inner map on each contributing coordinate, using the sign condition on a smaller support when needed. Projection of a diagonal to any one of its coordinates is an isomorphism, so the induced automorphism of that diagonal is inner as well. For type II targets only the block permutation is required.

   The prescribed new action therefore factors through a subgroup of this product. Each constituent has height at most $j-\omega(S)$, which is at most $j-1$. Product and section closure at that level supply the required bound. Thus $F'$ witnesses $A\in\mathcal C_j$. $\blacksquare$

---

<a id="7_height/3_closure::def::residual"></a>`def::residual` << [7_height/1_prices::def::height_data](1_prices.md#7_height/1_prices::def::height_data)

**Definition (Height residual).**
For $i\ge0$ put
$$
              D_i(P)=\bigcap\{N\trianglelefteq P:P/N\in\mathcal C_i\}.
$$
This is a characteristic subgroup by the invariance of the defining family. In particular $D_0(P)=P$.

The residual is the smallest normal subgroup that must be killed to obtain height at most $i$, once product and subgroup closure at that level are available. Indeed the diagonal map into the product of the qualifying quotients has kernel their intersection. For $i=0$ the only qualifying quotient is trivial.

---

<a id="7_height/3_closure::thm::height"></a>`thm::height` << [def::residual](#7_height/3_closure::def::residual), [7_height/1_prices::def::height_data](1_prices.md#7_height/1_prices::def::height_data), [1_groups/4_mass::def::mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass)

**Theorem (Height and characteristic witnesses).**
The height is monotone on sections and takes the maximum on direct products. For $N\trianglelefteq P$ one has
$$
                   h(P)\le h(N)+h(P/N)\le\tau_0(P).
$$
If $P\in\mathcal C_j$ and $j\ge1$, then $D_{j-1}(P)$ is a characteristic witness. For $P\le S_b$, $b\ge2$, one has $h(P)\le2^{45}\log b$.

**Proof.**

1. **Induction.** We prove the assertions in [induction](1_prices.md#7_height/1_prices::def::induction) successively. The base $\mathcal I(1)$ holds there. Given $\mathcal I(j)$ use [sections](#7_height/3_closure::lem::sections). Height is then monotone through level $j$, and on products equality follows since each factor is a quotient.

2. **Extensions.** For the extension step assume $h(P/N)=a$ and $h(N)=b$ with $a+b=j$. The cases with one zero are immediate. If both are positive use a characteristic witness $F$ for $N$ at height $b$ by induction. Then $F\trianglelefteq P$, and

   $$
                   h(P/F)\le (b-1)+a=j-1.
   $$

   For a simple type $T$ of this witness the action of $P$ prescribed by the definition of height extends the corresponding image of $N$ by a quotient of $P/N$. The sum of the two height bounds is at most $b-\omega(T)+a=j-\omega(T)\le j-1$. This proves the extension assertion using only earlier extensions.

   In more detail $F$ is characteristic in the normal subgroup $N$, hence normal in $P$. Each product of simple coordinates of a fixed isomorphism type is also characteristic in $F$ by its direct product description. For the prescribed action map $\alpha$ of $P$, the group $\alpha(N)$ is normal in $\alpha(P)$, and $\alpha(P)/\alpha(N)$ is an image of $P/N$. This identifies the two terms of the height sum used above. No extension bound of total height $j$ was used to prove itself.

3. **Integral mass bound.** If $\tau_0(P)\le j$, take a proper nontrivial normal subgroup when one exists. Both its integral mass and that of the quotient are smaller than $j$ by additivity in [size](../1_groups/4_mass.md#1_groups/4_mass::lem::size). The height bound follows by the extension just proved. For simple groups use $\omega(T)\le\tau_0(T)$ or the height-one abelian witness. The trivial group has height zero.

4. **Residuals.** Finally $P/D_{j-1}(P)$ embeds into a product of its defining quotients, all of height at most $j-1$. If $P\in\mathcal C_j$, this residual lies in every witness at this level and is normal there. It is thus a subgroup of the abelian part times a product of complete simple factors by the normal subgroup argument in [sections](#7_height/3_closure::lem::sections). Its prescribed actions are images on invariant subcollections of the original factors. This gives the characteristic witness and proves $\mathcal I(j+1)$.

5. **Symmetric groups.** For $b\ge5$ use $h(S_b)\le1+\omega(A_b)\le2^{45}\log b$ by [crossing](1_prices.md#7_height/1_prices::lem::crossing). For $2\le b\le4$ use the integral mass bound. Subgroup closure gives the assertion on permutation groups. $\blacksquare$

---

## Computing the witnesses

<a id="7_height/3_closure::lem::formula"></a>`lem::formula` << [def::residual](#7_height/3_closure::def::residual), [7_height/1_prices::def::price](1_prices.md#7_height/1_prices::def::price)

**Lemma (Computing a residual).**
Given the residuals through $D_{i-1}(P)$ for $i\ge1$, put $R=D_{i-1}(P)$. Among kernels $L$ of surjections $R\to T$ onto nonabelian simple groups retain those with $\omega(T)\le i$ for which $D_{i-\omega(T)}(P)$ normalizes $L$ and, for type I, acts on $R/L$ by inner automorphisms. Then
$$
                        D_i(P)=R'\cap\bigcap_{L\text{ retained}} L .
$$

**Proof.**

1. **The proposed intersection.** Call the right hand side $W$. The family is invariant under $P$ and $W\trianglelefteq P$. The image $R/W$ is the product of its abelianization and the selected simple quotients by [diagonals](../1_groups/2_sections.md#1_groups/2_sections::lem::diagonals). Distinct kernels exclude diagonal identifications. Since $P/R\in\mathcal C_{i-1}$ and each prescribed action kills the appropriate residual, $P/W\in\mathcal C_i$ by [height](#7_height/3_closure::thm::height) and the definition of height. Thus $D_i(P)\le W$.

   Distinct kernels are important here. If two projected factors belonged to the same diagonal, they would be related by an isomorphism and their maps from $R$ would have the same kernel. The selected kernels therefore give independent factors. The image on the abelianization splits off by perfection. For a fixed type the group $D_{i-\omega(T)}(P)$ fixes every selected kernel of that type, and in type I acts by inner automorphisms on each quotient. Hence the prescribed action is an image of $P/D_{i-\omega(T)}(P)$ and meets the exact height requirement.

2. **The reverse inclusion.** Conversely let $P/N\in\mathcal C_i$ and take any witness there. The image of $R$ lies in it by the residual definition and is normal there. Its remaining simple factors are complete factors of the witness, permuted in invariant collections. Each projection has a retained kernel since the required action has height at most $i-\omega(T)$ and kills the corresponding residual. The abelian projection kills $R'$. Therefore $W\le N$ for every such $N$, proving equality. $\blacksquare$

---

<a id="7_height/3_closure::thm::compute"></a>`thm::compute` << [def::residual](#7_height/3_closure::def::residual), [7_height/1_prices::def::price](1_prices.md#7_height/1_prices::def::price), [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes)

**Theorem (Effective height).**
For a permutation quotient $Q\in\widehat\Gamma_d$ its height and, for $Q\ne1$, its characteristic witness at that height can be computed in $F_d^{O(1)}N^{O(1)}$ bit operations without intersection requests. The simple factors in the witness and their transport under generators are supplied on the domains of [sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes). Their stored data have size $P^{O(1)}N^{O(1)}$.

**Proof.**

1. **Listing the kernels.** Apply [formula](#7_height/3_closure::lem::formula) until the residual is trivial. Let $1=R_0<\cdots<R_a=R$ be an ascending chief series of $R$, and suppose $\psi:R\to T$ is onto a nonabelian simple group. Choose the first $b$ with $\psi(R_b)\ne1$. This image is normal in $T$, hence is $T$. The induced map $R_b/R_{b-1}\to T$ has kernel invariant under $R$, so it is an isomorphism by chief minimality.

   Conjugation of $R$ on this layer now corresponds to conjugation by $\psi(R)$ on $T$. Since $T$ is centerless,

   $$
                  \ker\psi=C_R(R_b/R_{b-1}).
   $$

   This shows that the chosen series lists a candidate for every required kernel, even if a given simple type occurs repeatedly.

   Conversely, for each nonabelian simple chief layer use its centralizer if the index equals the layer order. The conjugation image contains the inner group, so equality makes the image exactly that group. Compute these groups by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). Check normalizations by conjugating generators. All intersections in the residual formula are of normal subgroups of $R$, so [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps) applies.

   There is a distinction between finding $L$ from a chief layer and testing the action on $R/L$. A generator $g$ of $D_{i-\omega(T)}(P)$ need not preserve the particular chief series of $R$. First check $L^g=L$. If this fails, discard $L$. Otherwise the map $xL\mapsto g^{-1}xg L$ is well defined. Identify $R/L$ with the inner image on the selected simple chief layer. Lift generators of this image to $R$, conjugate the lifts by $g$, and project back using that identification. Changing a lift multiplies it by an element of $L$, which disappears after projection. This computes the actual quotient automorphism for the inner test.

2. **Alternating groups.** Recognize the simple groups and maps by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). For $A_t$, $t\ge7$, test inner action by the sign of the inducing permutation. In degrees five and six use the full table for this test. Use [price](1_prices.md#7_height/1_prices::def::price) for the type and price. Compute $\tau_0(A_t)$ from the integer cap and the binary length of $t!/2$. Compute $\lfloor B(t)\rfloor$ as the binary length of $t^{C_{\rm alt}}$ minus one and minus $C_{\rm alt}/2$.

3. **All other groups.** Use a table and put $a=\lceil\log|T|\rceil=O(r^2)$ by [letters](../1_groups/3_services.md#1_groups/3_services::lem::letters). Compare with the list of inner automorphisms. Here $\tau_0(T)=\lfloor\log|T|\rfloor$ is obtained directly from the group order.

   For the price consider just prime powers $q$ and integers $m\ge2$ with $q^{2m-1}\le2^{2\tau_0(T)}$. A larger value cannot reduce the price below $\tau_0(T)$. Thus $\log|\operatorname{PGL}_m(q)|=O(a^2)$. Construct the fields by [field_cost](../2_algebra/1_fields.md#2_algebra/1_fields::thm::field_cost), list the projective matrices, and try the images of at most $a$ generators. Check well-definedness, multiplication and injectivity on the table. Minimize $q^{2m-1}$ over successes, using type I if there are none.

   The search is finite with the claimed dependence on $a$. Indeed $q\ge2$ and $m\ge2$ give $m=O(a)$ and $q\le2^{O(a)}$. More precisely $(2m-1)\log q\le 2a$, so $m^2\log q=O(a^2)$. There are at most $2^{O(a^2)}$ matrices for each pair. A generating list of length at most $a$ is obtained by adding an element outside the current subgroup, which at least doubles its order. For each trial extend the generator assignments along a table traversal and check all multiplication relations. This costs $2^{O(a^3)}$ in all.

   Compute $\lceil c\theta(T)\rceil$ by integer comparison of $q^{c(2m-1)/2}$ with powers of two. Compute the least nonnegative integer $k$ with $2^{k^2}\ge|T|^{(c')^2}$ for the other ceiling. Take the minimum in [price](1_prices.md#7_height/1_prices::def::price). The cost of the searches, including field construction with characteristic charged by value, is $2^{O(a^3)}=F_d^{O(1)}$. Only the price, type and group data leave these searches.

4. **Output.** At most $\tau_0(Q)\le\log|Q|$ residual updates suffice by [height](#7_height/3_closure::thm::height). The first trivial residual gives the height since $Q/D_i(Q)\in\mathcal C_i$. At positive height the preceding residual is a witness. Its center is the abelian part and its derived group is a product of nonabelian simple groups. Find these factors, their generator actions and the center by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). The number of updates, chief layers and kernel comparisons is polynomial in the cover data. Discard the temporary projective matrix searches. Store compressed generators and the actions on small domains. $\blacksquare$
