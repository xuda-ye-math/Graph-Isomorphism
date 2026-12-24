---
namespace: 5_positions/6_components
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/5_compact.md
  - ../3_algebra/1_fields.md
---

# The simple factors seen by linear actions

A quotient which is a direct product of simple groups retains more information than a list of composition factors. We first bound the number of simultaneous projections of an irreducible group. We then keep the field of definition in this count. The second estimate limits the largest minimum permutation degree of a simple quotient when many quotients are present at once.

<a id="5_positions/6_components::def::rank"></a>`def::rank` << [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters)

**Definition (Number of simultaneous simple quotients).**
For a finite group $H$ let $\operatorname{rk}_{\mathrm{ss}}(H)$ be the largest $u$ for which $H$ maps onto a direct product of $u$ nonabelian simple groups, with repetitions allowed. The empty product is allowed. The rank counts the coordinates of one quotient. The quantity $\log\beta(H)$ sums the log orders of all nonabelian composition factors along a series.

---

<a id="5_positions/6_components::lem::rank_rules"></a>`lem::rank_rules` << [def::rank](#5_positions/6_components::def::rank)

**Lemma (Three rank bounds).**
For a normal subgroup $L\trianglelefteq H$,
$$
 \operatorname{rk}_{\mathrm{ss}}(H)
 \le\operatorname{rk}_{\mathrm{ss}}(L)+\operatorname{rk}_{\mathrm{ss}}(H/L).
$$
For homomorphisms $H\to H_j$ onto their images $H_j$ with solvable common kernel, the rank of $H$ is at most the sum of the ranks of the $H_j$. A transitive permutation group of degree $a$ has rank at most $2\log a$.

**Proof.**

In a simple product quotient the image of $L$ is a subproduct. Indeed commutators with any factor to which it projects nontrivially recover that factor. The remaining factors are a quotient of $H/L$.

For the second assertion fix a simple coordinate of the quotient. If every individual kernel mapped onto this coordinate, their intersection would map onto it by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images). This contradicts solvability. Assign the coordinate to a kernel mapping trivially. All coordinates assigned to the same kernel give one joint quotient of the corresponding $H_j$. Finally every proper subgroup index is at least two, so [orbit_product](../2_groups/5_compact.md#2_groups/5_compact::lem::orbit_product) gives the transitive bound. $\blacksquare$

---

<a id="5_positions/6_components::lem::geometric"></a>`lem::geometric` << [def::rank](#5_positions/6_components::def::rank)

**Lemma (Primitive linear groups).**
Let $J$ be a finite irreducible subgroup of $\operatorname{GL}_m(\overline E)$ over an algebraic closure. Suppose it preserves no nontrivial direct sum decomposition up to permutation of the summands. Write $Z$ for its scalar subgroup. There is $A\trianglelefteq J$ containing $Z$ such that
$$
 A/Z=\prod_{\nu=1}^h T_\nu,\quad
 h\le\log m,\quad
 \log\beta(J/A)=O(\log^2(m+2)),\quad
 \operatorname{rk}_{\mathrm{ss}}(J)\le7\log m ,
$$
where each $T_\nu$ is nonabelian simple. On $A/Z$ each coordinate's full inner automorphism group is induced independently of the other coordinates by elements of $A$.

**Proof.**

1. **Normal subgroups.** Restriction to a normal subgroup is a sum of simple modules. The translates of one simple submodule span the whole space by irreducibility, and any sum of simple submodules is semisimple. The isotypic summands are permuted by $J$, so there is just one by primitivity. Every abelian normal subgroup thus acts by scalars, since its simple modules over the algebraic closure have dimension one.

   Start with $C=J$. While $C>Z$, take inside $C/Z$ a minimal nontrivial normal subgroup of $J/Z$ and denote its full inverse image by $U_j$. Replace $C$ by $C\cap C_J(U_j)$. The group $C$ stays normal, each $U_j$ commutes with its predecessors and $Z(U_j)=Z$ by the abelian observation. Since $U_j>Z$, the centralizer strictly decreases. At the end $C=Z$.

   A minimal normal subgroup is either elementary abelian or a direct product of isomorphic nonabelian simple groups permuted transitively. To see this, take inside it a minimal nontrivial normal subgroup of that subgroup and all its conjugates under the ambient group. They generate by minimality and distinct conjugates commute. In the abelian case the prime torsion is characteristic. Otherwise the conjugates are centerless by minimality, meet the products of the others trivially and are simple by the resulting direct product decomposition.

2. **Tensor dimensions.** Denote the elementary quotients by $U_j/Z\simeq\mathbb F_{p_j}^{e_j}$ and write $h_j$ for the number of simple factors of each nonabelian quotient. Let $A$ be the product of $Z$ with all the nonabelian-type $U_j$. Modulo $Z$ these products are direct, since the subgroups commute and the nonabelian quotients have trivial center. This gives $h=\sum_j h_j$ and the independent inner automorphisms in the statement.

   For each simple coordinate take the stable derived subgroup of its inverse image in $U_j$. It is perfect and maps onto that coordinate with central kernel. Two of these subgroups commute, since their commutators are central and for a fixed second element the commutator map on the first is a homomorphism. Their product together with the elementary-type $U_j$ is normal in $J$, as the construction is invariant under permutations of the coordinates.

   Take one simple constituent of this normal product and inflate it to the external product of the commuting groups. Over the algebraic closure a simple module of a product is a tensor product. Indeed for one factor the translates of a simple submodule $X$ by the other factors span the simple product module. They are isomorphic copies, and the evaluation map from $X$ tensored with its multiplicity space is an isomorphism by Schur's lemma. The other factors act irreducibly on that space. Iterate this argument.

   Every perfect factor contributes dimension at least two. Otherwise it acts trivially on the constituent, hence on all its copies and on the original faithful space. For an elementary-type $U_j$, the commutator pairing modulo $Z$ is nondegenerate because $Z(U_j)=Z$. Its values are scalars acting by their actual values on the constituent.

   In the corresponding tensor factor the matrices of representatives of $U_j/Z$ are simultaneous eigenvectors for conjugation by $U_j$, with distinct characters. A shortest nonzero dependence could be shortened by applying an element separating two characters and subtracting a scalar multiple. Hence these matrices are independent. The dimension of the endomorphism space is at least $p_j^{e_j}$. Multiplying the dimension bounds gives
   $$
         h+\tfrac12\sum_{j\ \mathrm{elementary}}e_j\log p_j\le\log m.
   $$

3. **The quotient.** Map $J$ simultaneously to the automorphism groups of the elementary quotients and to the permutations of the $h_j$ factors in each other quotient. Let $L$ be the kernel. It contains $A$. Its action on the latter factors is coordinatewise and realizes all inner actions via $A$. The quotient action modulo inners is solvable by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer).

   The subgroup acting trivially on all $U_j/Z$ maps to $\prod_j\operatorname{Hom}(U_j/Z,Z)$ by $g\mapsto(uZ\mapsto u^{-1}u^g)_j$. Scalar differences give homomorphisms in both variables since $Z$ is central. The joint kernel is the final centralizer $Z$. Hence this subgroup is solvable, and $L/A$ is solvable. We have
   $$
   \log\beta(J/A)\le\log|J/L|
       \le\sum_{j\ \mathrm{elementary}} e_j^2\log p_j+\log(h!)
       =O(\log^2(m+2)).
   $$

4. **The rank.** Each elementary action is irreducible over $\mathbb F_{p_j}$ by minimal normality. Its image is faithful on any one nonzero vector orbit, since the orbit spans. That transitive degree is at most $p_j^{e_j}$. The factor permutations are transitive of degrees $h_j$. Applying [rank_rules](#5_positions/6_components::lem::rank_rules) first to the image $J/L$ and then to $L$ gives
   $$
   \operatorname{rk}_{\mathrm{ss}}(J)
   \le h+2\sum_{j\ \mathrm{elementary}} e_j\log p_j
       +2\sum_{j\ \mathrm{nonabelian}}\log h_j
   \le 7\log m .
   $$
   Here the contribution of $L$ is at most $h$ by its composition factors. Empty families contribute zero, including for $m=1$. $\blacksquare$

---

<a id="5_positions/6_components::thm::linear_rank"></a>`thm::linear_rank` << [def::rank](#5_positions/6_components::def::rank)

**Theorem (Rank on an irreducible space).**
If a finite group $J$ acts faithfully and irreducibly on a space of dimension $n$ over a finite field or its algebraic closure, then $\operatorname{rk}_{\mathrm{ss}}(J)\le7\log n$.

**Proof.**

1. **Extension.** Over a finite field take a simple submodule after extending scalars to the algebraic closure. The sum of its field Frobenius conjugates is defined over the initial field, since its unique reduced row echelon basis is Frobenius invariant. Thus it spans the entire module by irreducibility. All the conjugates have the same group kernel, so the chosen simple submodule is faithful. Its dimension is at most $n$. It suffices to work over the closure.

2. **One block.** Choose a permuted direct sum decomposition with as many nonzero summands as possible, say $a$ of dimension $m$. The action on them is transitive. A summand stabilizer acts irreducibly on its summand, since translates of a proper nonzero submodule would sum to a proper nonzero invariant subspace. Its image is primitive, since a further decomposition transports to all summands and refines the chosen one.

   Consider a surjection onto a product of nonabelian simple groups. The kernel $D$ of the permutation of the summands maps onto a subproduct. The other factors number at most $2\log a$ by [rank_rules](#5_positions/6_components::lem::rank_rules). For a factor in the subproduct the kernels of $D$ on the separate summands are normal in $D$ and conjugate in $J$. Their images in this factor are all trivial or all full. The latter contradicts [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images) because the kernels intersect trivially.

   If $g$ stabilizes a chosen summand and acts trivially there, then $[g,D]$ lies in its kernel in $D$. The image of $g$ therefore centralizes the full subproduct on those coordinates and projects trivially there. Thus the image of the summand stabilizer on **one** summand maps onto the whole subproduct, since already $D$ does. Apply [geometric](#5_positions/6_components::lem::geometric) to bound its rank by $7\log m$. The sum is at most $7\log(am)$. $\blacksquare$

---

## Simultaneous quotients over the original field

<a id="5_positions/6_components::lem::degree"></a>`lem::degree` << [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Lemma (Index in a permutation section).**
A nonabelian simple quotient $T$ of a subgroup of $S_a$ satisfies $\mu(T)\le a$.

**Proof.**
Induct on $a$. Act on the orbits of the kernel. A nontrivial action of $T$ there is faithful and a moved point gives the required index. Otherwise the kernel has the same orbits as the whole group. A point stabilizer still surjects, since the image of that point under any element can be matched by an element of the kernel. Use the remaining $a-1$ points. A quotient of this kind cannot occur on at most one point. $\blacksquare$

---

<a id="5_positions/6_components::thm::field_rank"></a>`thm::field_rank` << [def::rank](#5_positions/6_components::def::rank), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Theorem (Rank and field size together).**
Let $J\le\operatorname{GL}_n(q)$ be irreducible over $\mathbb F_q$ and let $\theta:J\to\prod_{j=1}^k T_j$ be onto a product of nonabelian simple groups with $k>0$. There are absolute $c>0,C$ with
$$
               2^{ck}\max_j\log\mu(T_j)\le C n\log q.
$$
There is no restriction on $\ker\theta$.

**Proof.**

1. **Induction scale.** Use $c=1/14$. By [linear_rank](#5_positions/6_components::thm::linear_rank) we have $2^{ck}\le\sqrt n$. Thus a coordinate with $\mu(T_j)\le\max(n^2,7\log n)$ already satisfies the conclusion for one sufficiently large absolute $C$. Induct on $n$ simultaneously over all finite fields. Dimension one gives no such quotient.

2. **Permuted summands.** Suppose there are $z\ge2$ permuted summands over the original field, of dimension $s=n/z$. Let $B$ be the kernel of their permutation. Its image is a subproduct with $k_1$ coordinates. The remaining $k_2=k-k_1$ coordinates are a quotient of a transitive group of degree $z$, so $k_2\le2\log z$ by [rank_rules](#5_positions/6_components::lem::rank_rules) and their indices are at most $z$ by [degree](#5_positions/6_components::lem::degree).

   For each coordinate in the image of $B$, all kernels of $B$ on the individual summands are killed. Indeed the kernels are conjugate and the coordinate is preserved by conjugation in the target. Were they all onto at that coordinate, their trivial intersection would be onto by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images). An element acting trivially on a chosen summand commutes with $B$ modulo the kernel there, so its image centralizes the entire subproduct in these coordinates. Consequently the stabilizer image on this one summand maps onto their product. It is irreducible by the translation argument of [linear_rank](#5_positions/6_components::thm::linear_rank).

   Apply induction for $k_1>0$ and multiply by $2^{ck_2}\le z$. This proves the required estimate on the first coordinates with the same $C$. The rest have already been handled by their small indices.

3. **A larger field.** In the primitive case restriction to each normal subgroup is homogeneous semisimple over the given field, by the translate and isotypic arguments of [geometric](#5_positions/6_components::lem::geometric). In particular any one simple constituent gives a faithful representation of that subgroup. If an abelian normal subgroup $D$ acts by more than scalars, the algebra $E=\mathbb F_q[D]$ in this representation is a proper field extension. Indeed its commutative action on one simple constituent factors through a field, and the copies have the same kernel.

   The centralizer $J_0=C_J(E)$ has cyclic quotient in $J$ and therefore maps onto the full perfect target. A simple $\mathbb F_q J_0$-submodule $X$ is faithful on $J_0$ and stable under $E$ since $D\le J_0$. It is irreducible over $E$ as well. Apply induction in dimension $\dim_E X<n$. The right side does not grow since $(\dim_E X)\log|E|=(\dim_{\mathbb F_q}X)\log q\le n\log q$.

4. **The scalar case.** Suppose all abelian normal subgroups are scalar. Use step 1 of [geometric](#5_positions/6_components::lem::geometric) to choose commuting normal groups $U_i$ over the scalar subgroup $Z$ with common centralizer $Z$ and $U_i/Z$ minimal normal in $J/Z$. This selection uses only the scalar assertion just established. Write $U=\prod_i U_i$.

   For an elementary factor the commutator pairing on $U_i/Z$ is nondegenerate since $Z(U_i)=Z$. Its representative matrices have distinct scalar characters under conjugation as in [geometric](#5_positions/6_components::lem::geometric). Hence $|U_i/Z|\le n^2$ over the original field. For $U_i/Z=S_i^{h_i}$ use the faithful simple constituent of $U_i$ and [linear_rank](#5_positions/6_components::thm::linear_rank) to get $h_i\le7\log n$.

   If $\theta_j$ kills $U$, consider the kernel $D_0$ of the joint action on the elementary layers as sets of elements and on the individual factor names of the other layers. It contains $U$. As in step 3 of [geometric](#5_positions/6_components::lem::geometric) the quotient $D_0/U$ is solvable. Indeed ignore the solvable outer images, cancel the inner maps simultaneously using $U$, and use the homomorphisms to $Z$ on the kernel of all layer actions. Thus $\theta_j(D_0)=1$. By [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images) this coordinate factors through a single permutation image of degree at most $\max(n^2,7\log n)$. Apply [degree](#5_positions/6_components::lem::degree) and step 1.

5. **A visible component.** Otherwise some $U_i$ maps onto $T_j$, and $Z$ is killed. The layer is nonabelian. Its simple factors are conjugate under $J$ and hence all map onto $T_j$. Distinct ones commute, so $h_i=1$. The stable derived subgroup $Q$ of $U_i$ is perfect with central kernel $Z(Q)$ over $T_j$. Its joint image is the pure coordinate $T_j$ since it is a normal subproduct and has just one nonabelian composition factor.

   For $g\in J$ choose $v\in Q$ with the same $j$-th image. Conjugation by $gv^{-1}$ acts trivially modulo $Z(Q)$ on $Q$. Its discrepancy is a homomorphism $Q\to Z(Q)$ and vanishes. Thus $J=Q C_J(Q)$ and the centralizer maps onto the other $k-1$ coordinates.

   Write the restriction to $Q$ as $X^m$ with $X$ simple and faithful. By [degree](#5_positions/6_components::lem::degree) on the vectors of $X$ we have $\log\mu(T_j)\le(\dim X)\log q$. The centralizer acts faithfully and irreducibly on $\operatorname{Hom}_Q(X,V)$ over the finite field $\operatorname{End}_Q(X)$, where $V=\mathbb F_q^n$. Indeed evaluation identifies the original space with the tensor product of $X$ and this multiplicity space over that field. A proper nonzero invariant multiplicity space would therefore give one for $J$.

   Apply [linear_rank](#5_positions/6_components::thm::linear_rank) in dimension $m$ to get $k-1\le7\log m$. We conclude
   $$
         2^{ck}\log\mu(T_j)\le 2^c m(\dim X)\log q=2^c n\log q .
   $$
   The induction closes with a single absolute $C$. Neither this argument nor [geometric](#5_positions/6_components::lem::geometric) requires finding the component subgroups algorithmically. $\blacksquare$
