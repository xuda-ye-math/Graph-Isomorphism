---
namespace: 10_abelian/3_preliminary
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/4_mass.md
  - ../2_groups/5_compact.md
  - ../3_algebra/1_fields.md
  - ../8_height/2_linear.md
  - ../8_height/3_closure.md
  - ../9_structure/1_matching.md
  - ../9_structure/2_layers.md
  - ../9_structure/4_common.md
  - 1_equations.md
  - 2_homogeneous.md
---

# Large normal factors and preliminary intersections

An independent kernel image can have mass much larger than its module dimension. When this occurs we isolate a characteristic perfect subgroup. For a split we test the larger block stabilizer and use one action on the simple factors of all blocks.

## A characteristic perfect subgroup

<a id="10_abelian/3_preliminary::def::heavy"></a>`def::heavy` << [2_groups/4_mass::def::mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass)

**Definition (Large-factor test).**
For a finite group $K$ put $R=\operatorname{Rad}(K)$, its solvable radical. For each preimage $P$ of a minimal normal subgroup of $K/R$, take $E=P^{(\infty)}$, the terminal derived group of $P$. Put $Z=Z(E)$. Accept the candidate only when $[E,R]=1$, $E/Z=T^r$ for a nonabelian simple $T$ with $K$ transitive on the factors, and
$$
                      \tau(E/Z)>2(\tau(K/E)+\log |Z|).
$$
A group with no such minimal normal subgroup has no accepted candidate.

---

<a id="10_abelian/3_preliminary::lem::normalizer"></a>`lem::normalizer` << [2_groups/4_mass::def::mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass)

**Lemma (Normalizer and dual dimensions).**
Let $K\le \operatorname{GL}_m(p)$ act irreducibly for prime $p$ and put $w=m\log p$. For $N\trianglelefteq K$ one has
$$
 \begin{aligned}
     \tau(K/NC_K(N))&\le46w,\\
     \tau(K/N)&\le47w &&\text{if }\log |N|>w,\\
     \tau(K/C_K(N))&\le47w &&\text{if }\log |N|\le w.
 \end{aligned}
$$

**Proof.**

1. **Abelian cost.** The affine group of translations extended by $K$ acts primitively because any block containing zero is an additive subgroup invariant under $K$. By the primitive abelian-factor estimate in [GMP](../references.md#references::ref::GMP), the log orders of the abelian composition factors of $K$ sum to at most $4w$. Indeed the degree is $p^m$, the prime divides the degree and the exponent $1+\log_9(48\cdot24^{1/3})$ is less than four.

   To check primitivity, if a block $X$ contains zero and $x\in X$, its translate by $x$ meets $X$ at $x$ and is therefore $X$. Hence $X$ is closed under addition and inverses. Over the prime field this is a subspace, and $K$ preserves the block containing zero. Irreducibility gives $X=0$ or the entire space. The composition factors of $K$ occur in the affine group as those of the quotient by translations, so the primitive estimate applies to their abelian part.

2. **Dual bounds.** On restriction to $N$ there are $t$ isotypic components permuted transitively by $K$. Each is the sum of $a$ copies of a simple module of dimension $v$ with commuting field $\mathbb F_{p^f}$. Thus $m=tav$. Let $N_i$ be the action of $N$ on one copy in component $i$. The joint map to those images is faithful. Its factors are subgroups of $\operatorname{GL}_{v/f}(p^f)$. The centralizer preserves the components and acts on each through $\operatorname{GL}_a(p^f)$, by the commuting-field construction of [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). Therefore

   $$
             \log|N|\le tv^2(\log p)/f,\qquad
             \log|C_K(N)|\le tfa^2\log p .
   $$

   The two estimates account for different actions. On one simple copy the image of $N$ is linear in dimension $v/f$ over $\mathbb F_{p^f}$, hence its log order is at most $v^2(\log p)/f$. Identical copies give the same kernel. On all $a$ copies of this type, a commuting map is an $a$-by-$a$ array of intertwiners in the commuting field. This gives at most $fa^2\log p$ bits of order. Take products over the $t$ isotypic components in the respective estimates.

3. **Outer actions.** Charge the permutation of components at most $10t$ by [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size). The kernel induces automorphisms of each $N_i$ realizable by a linear normalizer in dimension $v$. Indeed conjugating a simple type by a component stabilizer gives an isomorphic type, and an intertwiner realizes this automorphism. Its image modulo inner maps costs at most $32v\log p$ in log order.

   For $p^v>3^{16}$ use the irreducible normal-subgroup bound of [GMP](../references.md#references::ref::GMP) on $N_i$ and its linear normalizer. The theorem bounds the index of $N_i$ in that normalizer by $p^v$, hence also the size of the induced outer image. Otherwise $v<26$ and the bound follows from the full linear group order.

   Explicitly let $H_i$ be the full normalizer of $N_i$ in $\operatorname{GL}_v(p)$. The simple type is over $\mathbb F_p$, so $N_i$ acts irreducibly over the field required in the normalizer theorem. The induced outer action is a quotient of a subgroup of $H_i/N_i$. In the small range $v\le16\log 3<26$, so $\log|H_i|\le v^2\log p\le32v\log p$. This gives the same allowance in both ranges.

   Write $K_1$ for the kernel on the isotypic components, $K_2$ for the kernel in $K_1$ of the induced outer actions, and $D$ for the image of $K_2$ acting on $N$. Since the $N_i$ separate points, $D$ embeds into $Y=\prod_i\operatorname{Inn}(N_i)$. The image $I$ of $N$ is normal in $D$ and projects onto every factor of $Y$. Thus

   $$
               D/I\ \le\ N_Y(I)/I
   $$

   is solvable by the subdirect product lemma of [GMP](../references.md#references::ref::GMP). Here $C_K(N)$ fixes the components and acts trivially on $N$, so $D/I\simeq K_2/NC_K(N)$. This quotient is a subnormal section of $K$ and its mass is at most $4w$ by the abelian cost above.

   Here is a direct verification of the solvability used in this step. For a subdirect product $I\le Y$ set $U=N_Y(I)$. Every coordinate kernel in $U$ maps onto $U/I$, since an element of $I$ can cancel any prescribed coordinate of an element of $U$. If $U/I$ were nonsolvable, its last derived subgroup $P$ would be perfect and nontrivial. Take its preimage in $U$. The coordinate kernels in that preimage still map onto $P$, since the same cancellation uses $I$.

   The commutator of any two such kernels lies in their intersection and maps onto $[P,P]=P$. Induction gives a surjection of the intersection of all coordinate kernels onto $P$. Their intersection is trivial, a contradiction. In the application $N\le K_2\trianglelefteq K_1\trianglelefteq K$, so the solvable quotient under consideration contributes only abelian factors already counted for $K$.

   Adding the contributions gives $\tau(K/NC_K(N))\le10t+32tv\log p+4w\le46w$. If $\log |N|>w=tav\log p$, the first dual estimate forces $v>fa$. The second gives $\log|C_K(N)|\le tfa^2\log p<w$. Passing from $K/NC_K(N)$ to $K/N$ then adds less than $w$ in mass. If $\log|N|\le w$, passing instead to $K/C_K(N)$ adds at most $\tau(N)\le w$. This proves both estimates. $\blacksquare$

---

<a id="10_abelian/3_preliminary::lem::dominant"></a>`lem::dominant` << [def::heavy](#10_abelian/3_preliminary::def::heavy), [2_groups/4_mass::def::mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass)

**Lemma (An intrinsic choice on group pairs).**
If $E$ passes [heavy](#10_abelian/3_preliminary::def::heavy) in $K$, then $\tau(E)>\tau(K)/2$, and every $N\trianglelefteq K$ with $\tau(N)>\tau(K)/2$ contains $E$. Thus the successful $E$ is unique. Every isomorphism of pairs $(K,R_0)\to(K',R'_0)$ transports the outcome of the test in $K$, including $E\cap R_0$ and the decision $E\le R_0$.

**Proof.**
By [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size),
$$
            \tau(K)=\tau(E/Z(E))+\log|Z(E)|+\tau(K/E).
$$
The strict test gives $\tau(E/Z(E))>2\tau(K)/3$. The image of $E\cap N$ in the central quotient is a $K$-normal subgroup there, hence trivial or full by [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals) and transitivity. In the trivial case $\tau(K/N)\ge\tau(E/(E\cap N))\ge\tau(E/Z(E))>\tau(K)/2$, impossible. In the full case $E=(E\cap N)Z(E)$ and perfection gives $E\le N$.

Two successes therefore contain one another. Isomorphisms preserve the radical, the list of minimal normal subgroups in the quotient, terminal derived groups, centers and the mass test. Applying uniqueness after transport identifies the two choices. Intersecting with the distinguished subgroup gives the assertion about pairs. No comparison of selected matrix realizations is needed. $\blacksquare$

---

<a id="10_abelian/3_preliminary::thm::heavy"></a>`thm::heavy` << [def::heavy](#10_abelian/3_preliminary::def::heavy), [2_groups/4_mass::def::mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters)

**Theorem (Invariant alternative with coefficient 512).**
For the faithful irreducible group of [normalizer](#10_abelian/3_preliminary::lem::normalizer), the large-factor test accepts at most one candidate. If it accepts none then $\tau(K)\le512w$. Otherwise its unique candidate is characteristic, perfect and satisfies
$$
                    \tau(K/E)+\log|Z(E)|\le512w .
$$
For a permutation quotient in $\widehat\Gamma_d$ the choice is computable by group operations on the cover and simple factors on their small domains.

**Proof.**

1. **Existence above the bound.** Suppose $\tau(K)>512w$. Since $\tau(K)\le\log |K|$, there are successive terms $N<M$ in a chief series of $K$ with $\log|N|\le w<\log|M|$. By [normalizer](#10_abelian/3_preliminary::lem::normalizer),

   $$
          \tau(K/M)\le47w,\qquad \tau(N)\le w,\qquad
                             \tau(K/C_K(N))\le47w .
   $$

   An abelian chief factor $M/N$ would cost at most $4w$. If $(M\cap C_K(N))N=N$ then $M/N$ is a quotient of the image of $M$ in $K/C_K(N)$ and would cost at most $47w$. Both possibilities contradict $\tau(K)>512w$.

   In fact additivity already gives $\tau(M/N)>512w-47w-w=464w$. If $M\cap C_K(N)\le N$, the map $M\to M/N$ would factor through $M/(M\cap C_K(N))$, a subgroup of $K/C_K(N)$. This yields the contradictory $47w$ bound without making any assumption about how $N$ acts on other chief factors.

   Consequently $E_0=M\cap C_K(N)$ surjects onto the nonabelian chief factor $M/N$ by minimal normality. Its kernel is $Z(N)$, central in $E_0$. By [perfect_lifts](../8_height/2_linear.md#8_height/2_linear::lem::perfect_lifts), $E=E_0'$ is perfect with $E/Z(E)\cong M/N$. The action of $K$ is transitive on the simple factors. The solvable normal subgroup $E\cap R$ has trivial image in the centerless product, so $[E,R]\le Z(E)$. Perfection then gives $[E,R]=1$, since each resulting central commutator map on $E$ is a homomorphism.

   The center of $E$ is abelian normal in $K$ and hence contained in $R$. Thus $ER/R$ is a minimal normal subgroup in $K/R$, and $(ER)^{(\infty)}=E$ since $E$ is perfect and the quotient is solvable. Additivity gives

   $$
             \tau(K/E)+\log|Z(E)|=\tau(K/M)+\tau(N)\le48w.
   $$

   To check the equality, $M/N\simeq E/Z(E)$, so $\tau(M)-\tau(N)=\tau(E)-\log|Z(E)|$. Subtract from $\tau(K)$ and rearrange. Now $\tau(E/Z(E))>464w$ while twice the right side of the display is at most $96w$. This proves the strict test, including the required margin.

2. **Uniqueness.** Apply [dominant](#10_abelian/3_preliminary::lem::dominant), also to automorphisms of $K$. The result is characteristic. If $\tau(K)\le512w$, additivity gives the complementary bound immediately. Otherwise step 1 proves it for the unique success.

3. **Computation.** Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) to obtain $R$ and to list the minimal normal subgroups of the radical-free quotient $K/R$. Take their full preimages in $K$. Compute terminal derived groups and centers, test the actions and compare masses by integer arithmetic as in [second](../9_structure/4_common.md#9_structure/4_common::thm::second). All comparisons in the invariant test use only the abstract groups. $\blacksquare$

---

## Restoring a direct input

<a id="10_abelian/3_preliminary::def::direct"></a>`def::direct` << [10_abelian/1_equations::def::preliminary](1_equations.md#10_abelian/1_equations::def::preliminary), [def::heavy](#10_abelian/3_preliminary::def::heavy)

**Definition (Direct preliminary input).**
For a task from [nonprincipal](1_equations.md#10_abelian/1_equations::prop::nonprincipal) or [principal](2_homogeneous.md#10_abelian/2_homogeneous::prop::principal), write $K_i$ for the mutually isomorphic kernel factors in $\mathcal E$. Each acts faithfully and irreducibly on a space with dimension times $\log p$ at most $v_i$. Write the two sides as $A=D^\circ$ and the transporter $Bz$. Over the successful top coset the source kernel $\Delta$ of $A$ projects onto all $K_i$ and the source kernel of $B$ is independent across coordinates.

One can first restrict to this top coset and right translate by the inverse of a lift in $A$. The new first side is a subgroup, both sources project onto the same top and $z$ can be chosen of trivial top. The kernel assertions follow from [copies](1_equations.md#10_abelian/1_equations::lem::copies) since a restriction on the top does not shrink either source kernel. Transport between the abstract coordinate groups is known from the original input even if this top is no longer transitive.

---

<a id="10_abelian/3_preliminary::lem::direct"></a>`lem::direct` << [def::direct](#10_abelian/3_preliminary::def::direct), [9_structure/1_matching::def::local](../9_structure/1_matching.md#9_structure/1_matching::def::local), [9_structure/1_matching::def::ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [10_abelian/1_equations::def::layer](1_equations.md#10_abelian/1_equations::def::layer)

**Lemma (Direct preliminary reduction).**
If the large-factor test fails on the direct coordinates, use one ordinary task of mass at most $512m_{\rm R}$. Otherwise let $E_i,Z_i$ be the successful subgroups and their centers. One ordinary task with kernel factors $K_i/E_i$, followed by the abelian procedure on the $Z_i$, suffices together with independent linked-row matching. Each remaining kernel factor, including each one from that abelian procedure, is a section of some $K_i/E_i$, and
$$
  \sum_i(\tau(K_i/E_i)+\log|Z_i|)\le512m_{\rm R},
        \qquad \tau(K_i/E_i)<\tfrac12\tau(K_i).
$$

**Proof.**

1. **Testing and removing the centers.** Apply [heavy](#10_abelian/3_preliminary::thm::heavy) to each $K_i$. By [dominant](#10_abelian/3_preliminary::lem::dominant) the choices correspond under every original coordinate isomorphism, even if a restriction of the top has separated two coordinates. The failed case and the numerical bounds follow immediately from that theorem and the strict test. In the successful case quotient by $Z_*=\prod_i Z_i$. Keep $A,Bz,\Delta$ for the resulting images and put

   $$
       D_i^*=K_i/Z_i,\qquad F_i^*=E_i/Z_i=T^r,\qquad
       P_i^*=\operatorname{im}(D_i^*\to\operatorname{Aut}(F_i^*)).
   $$

   The $P_i^*$ are isomorphic with unique minimal normal subgroup $F_i^*$ by transitivity and the faithful inner action as in [rows](../9_structure/2_layers.md#9_structure/2_layers::lem::rows). Their position number satisfies $r\le\log |K_i|\le M_0$. Use [local](../9_structure/1_matching.md#9_structure/1_matching::def::local) on $r$ copies of $Y(T)$ in each individual row.

2. **Independent diagonals.** Take the maps of $\Delta$ to all $P_i^*$ and all $D_i^*/F_i^*$. These are jointly faithful since the inner action on $F_i^*$ has trivial kernel. Partition the $P_i^*$ by equality of projection kernels. Distinct kernels on that list are incomparable by equality of the indices. A projection kernel for $D_j^*/F_j^*$ cannot be contained in one for $P_i^*$, since otherwise $P_i^*$ would be a quotient of the smaller-mass group $D_j^*/F_j^*$. Indeed

   $$
                 \tau(D_j^*/F_j^*)=\tau(K_j/E_j)<\tau(F_i^*) .
   $$

   By [minimal](../9_structure/2_layers.md#9_structure/2_layers::lem::minimal), $\Delta$ contains an independent diagonal copy of $F_i^*$ on each part. Trivial residual projections ensure these copies lie inside $\prod_i F_i^*$ on the full coordinates.

   In detail, if $d\in\Delta$ is trivial in every residual quotient $D_j^*/F_j^*$, then every coordinate is already inside $F_j^*$. The conjugation map restricted to this product is injective by centerlessness. Hence the independent inner tuple supplied on the chosen class has a lift that is the identity in every other full coordinate. This is stronger than independence in the conjugation image alone.

3. **Matching and restoring.** Use $\rho$ for the top and conjugation action on all the $F_i^*$. Enlarge $\rho(A)$ to $\widehat A$ by allowing its kernel projections independently on the parts just formed. A part is determined by one coordinate. The kernel of $\rho(B)$ already has independent single-coordinate choices. The ambient stabilizer image on each row contains $P_i^*$, acts transitively on the $r$ factors and is a section of the ambient stabilizer. Use [diagonal](../9_structure/1_matching.md#9_structure/1_matching::thm::diagonal) to compute $\widehat A\cap\rho(Bz)$.

   Pull this answer back inside $Bz$, then intersect its image with the image of $A$ in the ambient quotient by $\prod_i F_i^*$. This is the ordinary child with coordinates $K_i/E_i$. If surviving values $b$ and $a$ there agree, $ba^{-1}$ belongs to $\prod_i F_i^*$ and its conjugation image lies in $\widehat A$. The inner tuples in that enlarged kernel are exactly the independent diagonals, because the equal-kernel isomorphisms identify the unique minimal normal subgroups. They are already in $A$, and conjugation is faithful on the product. Thus $b\in A$ and the pullback in the restricted second side is exact.

   For the last implication, let $f=b a^{-1}\in\prod_i F_i^*$. The projected test gives $\rho(b)\in\widehat A$ and $\rho(a)\in\rho(A)\le\widehat A$, so $\rho(f)$ is a trivial-top tuple in the expanded kernel. In one part all coordinates of that tuple are images under the equal-kernel isomorphisms of a single inner value. Step 2 supplies $f'\in\Delta\cap\prod_i F_i^*$ with that joint inner tuple, independently in each part. Injectivity on the product gives $f=f'$, so $b=f a\in A$.

   Lift all pairs agreeing modulo $Z_*$ by [pair](../9_structure/1_matching.md#9_structure/1_matching::lem::pair). Apply [equation](1_equations.md#10_abelian/1_equations::prop::equation) to the center layers with $F_i=E_i$ in [layer](1_equations.md#10_abelian/1_equations::def::layer). Since $E_i$ centralizes $Z_i$, the support conclusions of [faithful](1_equations.md#10_abelian/1_equations::lem::faithful) and [support](2_homogeneous.md#10_abelian/2_homogeneous::lem::support) give only sections of the indicated quotients. $\blacksquare$

---

## Restoring a split input

<a id="10_abelian/3_preliminary::def::split"></a>`def::split` << [10_abelian/1_equations::def::preliminary](1_equations.md#10_abelian/1_equations::def::preliminary), [10_abelian/2_homogeneous::def::blocks](2_homogeneous.md#10_abelian/2_homogeneous::def::blocks), [def::heavy](#10_abelian/3_preliminary::def::heavy)

**Definition (Preliminary input after a split).**
For the preliminary task of [split](2_homogeneous.md#10_abelian/2_homogeneous::prop::split), put $H=\mathcal E$, with top $P'=L/K'$ and actual kernel $\prod_j R_j$. Retain the containing block images $J_j$ that act faithfully on simple types of dimension $u/b$ and transport the pairs $(J_j,R_j)$ by $L$. The block charge is $v_j=(u/b)\log p$. The invariant test will be applied to $J_j$.

Retain the full ambient $\mathcal E$ for this task. Any restriction of allowed top elements is imposed on the two input cosets only. The full simultaneous image of $L$ in the ambient group is needed for transitivity in the aggregate test.

---

<a id="10_abelian/3_preliminary::lem::aggregate"></a>`lem::aggregate` << [def::split](#10_abelian/3_preliminary::def::split), [9_structure/1_matching::def::local](../9_structure/1_matching.md#9_structure/1_matching::def::local), [9_structure/1_matching::def::ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [10_abelian/1_equations::def::layer](1_equations.md#10_abelian/1_equations::def::layer)

**Lemma (Aggregate action after a split).**
A preliminary input after a split can be treated as an ordinary task of mass at most $512m_{\rm R}$, or admits the following reduction. In the latter case the successful $E_j$ in $J_j$ are contained in $R_j$. With $Z_j=Z(E_j)$, one has
$$
  \tau(R_j/E_j)+\log|Z_j|\le512v_j,\qquad
              \tau(R_j/E_j)<\tfrac12\tau(R_j).
$$
The reduction uses intersection in a product of the top and one local group on $br\le u\le M_0$ positions, where $E_j/Z_j=T^r$. There is one ordinary child with two copies of each $R_j/E_j$ and the abelian procedure on $\prod_j Z_j$. All kernel factors arising from this procedure are sections of the $R_j/E_j$.

**Proof.**

1. **Test on the containing images.** If [heavy](#10_abelian/3_preliminary::thm::heavy) gives the small alternative on $J_j$, use the section bound on $R_j$. Otherwise the image of $R_j\cap E_j$ in $E_j/Z_j$ is normal for $J_j$. It is trivial or full by transitivity. In the trivial case

   $$
                \tau(R_j)\le\tau(J_j/E_j)+\log|Z_j|\le512v_j .
   $$

   In the full case $E_j=(R_j\cap E_j)Z_j$, so perfection gives $E_j\le R_j$. The asserted estimates then follow from the strict test for $J_j$ and section monotonicity. By [dominant](#10_abelian/3_preliminary::lem::dominant) applied to the isomorphisms of pairs $(J_j,R_j)$ from [split](2_homogeneous.md#10_abelian/2_homogeneous::prop::split), the same alternative occurs on every block. The actual groups $R_j$ need not be transitive on the factors of $E_j/Z_j$.

   Indeed $R_j\le J_j$ and $E_j\le R_j$ in this branch. Thus $R_j/E_j$ is a subgroup of $J_j/E_j$. The strict test gives

   $$
       \tau(E_j/Z_j)>2(\tau(J_j/E_j)+\log|Z_j|)
                     \ge 2\tau(R_j/E_j).
   $$

   Since $\tau(R_j)=\tau(R_j/E_j)+\log|Z_j|+\tau(E_j/Z_j)$, this even gives a strict one-third bound for the quotient mass. Only the one-half estimate is used.

2. **One local action.** Quotient $H$ by $Z_*=\prod_j Z_j$ and write $\bar H=H/Z_*$. Put $F=\prod_j E_j/Z_j$ and let $B$ be the conjugation image of $\bar H$ on $F$. This group contains all inner maps. The lifts of $K$ are transitive on the blocks, and its block stabilizers induce the groups $J_j$ on the respective blocks. Thus $B$ is transitive on all $br$ factors.

   It is an image of the ambient group in $\widehat\Gamma_d$, so $B$ belongs to that class. Use [local](../9_structure/1_matching.md#9_structure/1_matching::def::local) on $br$ copies of $Y(T)$ with the common model of [compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact).

   The transitivity argument uses the full ambient simultaneous action. First take an element of $K$ sending the source block to the desired block. Then use the stabilizer of that block in $K$, whose image is the containing group $J_j$, to choose the required simple factor. Both elements lift through $L$ in the ambient action. A restriction of the top cosets being compared has no effect on the availability of these ambient maps.

   Restrict the faithful simple type for $J_j$ to $E_j$. The restriction is semisimple. After extension to an algebraic closure, its constituents together are faithful. The $r$ commuting perfect lifts supplied by [perfect_lifts](../8_height/2_linear.md#8_height/2_linear::lem::perfect_lifts) must each act nontrivially on at least one constituent. On a constituent where $s$ of them act nontrivially the dimension is at least $2^s$, by the tensor argument of [tensor_degree](../8_height/2_linear.md#8_height/2_linear::lem::tensor_degree) applied to their images. Summing over the constituents with multiplicity gives $r\le\sum s\le u/b$ since each lift is counted at least once and $2^s\ge s$.

   The initial homogeneous task came from one supported type with $u\log p\le M_0$ by [support](2_homogeneous.md#10_abelian/2_homogeneous::lem::support). Subsequent vector edges only decrease $u$. Thus $br\le u\le M_0$, and the compact degree is at most $3M_0d\log d$. This counts the $r$ factors of one block against its own dimension $u/b$. The same reasoning applies when the originating layer was a center inside a preliminary task.

3. **Paired intersection.** For the two cosets modulo $Z_*$ require equality in the joint image $\rho$ on $P'\times B$. Compute this intersection by [top](../9_structure/1_matching.md#9_structure/1_matching::lem::top) and lift all matching pairs by [pair](../9_structure/1_matching.md#9_structure/1_matching::lem::pair). Impose equality also in the quotient by $F$ by intersecting their image with the diagonal in

   $$
                           (\bar H/F)\times_{P'}(\bar H/F).
   $$

   This group has top $P'$ and two independent copies of each remaining kernel factor $R_j/E_j$. It gives one ordinary task. For a pair $(a,b)$ surviving both comparisons in $\bar H$, one has $ab^{-1}\in F$ by the diagonal test and $ab^{-1}\in\ker\rho$ by the first comparison. Conjugation by $F$ on itself is faithful, so $\ker\rho\cap F=1$ and $a=b$. The converse holds for every equal pair. Finally lift pairs through $Z_*$ and impose equality there as in [direct](#10_abelian/3_preliminary::lem::direct), with local abelian groups $Z_j$ centralized by $E_j$. The same support argument proves the section assertion. $\blacksquare$

---

<a id="10_abelian/3_preliminary::cor::charges"></a>`cor::charges` << [def::direct](#10_abelian/3_preliminary::def::direct), [def::split](#10_abelian/3_preliminary::def::split), [10_abelian/1_equations::def::preliminary](1_equations.md#10_abelian/1_equations::def::preliminary), [9_structure/2_layers::def::potential](../9_structure/2_layers.md#9_structure/2_layers::def::potential)

**Corollary (Charges and potential of a preliminary task).**
Consider the direct and split preliminary tasks constructed above. An ordinary conversion R to C leaves the potential unchanged. Call the remaining R tasks exceptional. Each of their outgoing edges to a nontrivial local kernel loses at least one in potential. In both kinds the total mass of ordinary children is at most $1024m_{\rm R}$ and the sum of abelian charges is at most $512m_{\rm R}$.

**Proof.**

The ordinary conversion keeps the actual kernel factors. In [direct](#10_abelian/3_preliminary::lem::direct) and [aggregate](#10_abelian/3_preliminary::lem::aggregate) every remaining kernel factor is a section of a quotient whose mass is less than half the old local mass. Height does not increase on sections by [height](../8_height/3_closure.md#8_height/3_closure::thm::height). Thus $h+\log\tau$ drops by at least one. Sum the two displayed estimates allowing two copies of each quotient and use the dimension bound of [equation](1_equations.md#10_abelian/1_equations::prop::equation) on the center. $\blacksquare$
