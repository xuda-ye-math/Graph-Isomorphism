---
namespace: 5_positions/11_rows
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../3_algebra/1_fields.md
  - ../3_algebra/4_affine.md
  - 2_lifts.md
  - 5_frames.md
  - 9_named.md
  - 10_kernels.md
---

# One batch with correlated labels

A step on named positions removes a batch of coordinates. We can afford to list its image locally. We cannot afford to start a new computation on the complement for every element of that image. The following construction separates the tests that require further comparisons from those that only combine previously computed answers.

<a id="5_positions/11_rows::def::batch"></a>`def::batch` << [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [5_positions/5_frames::def::frames](5_frames.md#5_positions/5_frames::def::frames), [5_positions/2_lifts::def::lifts](2_lifts.md#5_positions/2_lifts::def::lifts)

**Definition (Two projection kernels).**
In [named](9_named.md#5_positions/9_named::def::named) declare some listed positions active. All other positions and $P$ are passive. At an active position we have a matrix action $\eta_i:G_i\to\operatorname{GL}_{n_i}(Q_i)$ with central kernel. Use
$$
       u_i=1+\lceil\log|G_i|\rceil,\qquad
       b_i=\log\max_{g\in G_i}|g| .
$$
For a nonempty batch $B$ of active positions write $u(B)=\sum_{i\in B}u_i$ and $b(B)=\sum_{i\in B}b_i$. Let $K_B$ be the kernel in $H$ on the whole complement, including the passive part. Let $D_B$ be the kernel on $B$. Both projections here are to the original group labels, even if a matrix action has a kernel. Define
$$
      D_B^0=\{g\in D_B:\rho(g)\rho(k)=\rho(k)\rho(g)
                                      \text{ for all }k\in K_B\}.
$$
A row is a frame in the batch of length at most $4t$ for a supplied threshold $t\ge1$, followed by the empty test or a tuple of at most fourteen vectors in one batch position. Use [frames](5_frames.md#5_positions/5_frames::def::frames) on the $\eta_i$ images with this length bound. Include every such row. Its image under $g$ is obtained by the actual $\eta_i(g_i)$ and their duals.

---

<a id="5_positions/11_rows::lem::bounds"></a>`lem::bounds` << [def::batch](#5_positions/11_rows::def::batch)

**Lemma (Order and maximum element order).**
The subgroup $D_B^0$ is normal in $H$. It can be computed in polynomial time and
$$
            |H/D_B^0|\le 2^{2u(B)},\qquad
            \max_{z\in H/D_B^0}|z|\le 2^{2b(B)} .
$$

**Proof.**

1. **The commutator map.** The two kernels commute as they have disjoint supports. Their lift commutators are scalars, independent of the chosen lifts. Conjugation preserves the condition of literal commutation, proving normality. Multiplicativity gives an injection
   $$
                      D_B/D_B^0\ \hookrightarrow\
                             \operatorname{Hom}(K_B,F^\times).
   $$
   Evaluate on generator pairs. Equivalently compute the kernel on $D_B$ of genuine conjugation on the span of the $K_B$ lifts, using [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). The span is computed by linear closure under multiplication by generator lifts, since products differ from the prescribed lifts by scalars.

2. **The two bounds.** There are at most $|K_B|$ characters by the independence argument of [commutators](10_kernels.md#5_positions/10_kernels::lem::commutators). Each has order at most the largest element order in $K_B$, since its image in the finite multiplicative group is cyclic and a generator has a preimage. Both $K_B$ and $H/D_B$ embed in the batch product. There the order is at most $2^{u(B)}$ and every element order is at most $2^{b(B)}$. Multiply the two bounds in each case. For the second, raising an element to its quotient order puts it in the kernel. $\blacksquare$

---

<a id="5_positions/11_rows::def::comparison"></a>`def::comparison` << [def::batch](#5_positions/11_rows::def::batch)

**Definition (The preliminary spans).**
Put
$$
         U_x=\operatorname{span}_F\{x\rho(d):d\in D_B^0\},\qquad
         U_y=\operatorname{span}_F\{y\rho(d):d\in D_B^0\}.
$$
A preliminary match is a label $g$ with $U_x\rho(g)c=U_y$ for some $c\in C^\times$. For a successful representative $a$ choose such a $c_a$ and write $z=y(\rho(a)c_a)^{-1}$. Thus $U_z=U_x=U$. Work with the source group $H_1$ preserving $U$ up to units. Restore $a$ on the right at return.

---

<a id="5_positions/11_rows::lem::corrected"></a>`lem::corrected` << [def::comparison](#5_positions/11_rows::def::comparison), [5_positions/2_lifts::def::lifts](2_lifts.md#5_positions/2_lifts::def::lifts)

**Lemma (Action on the common span).**
The preliminary match is necessary. Its entire coset, or emptiness, can be computed in $2^{O(u(B))}N^{O(1)}$ time, as can corrected lifts $s(g)$ on $U$ for $H_1$ modulo $A_0^\times$, where
$$
               A_0=\{c|_U:c\in C,\ Uc\subseteq U\}.
$$
Every $A_0$-unit lifts to a preserving $C$-unit. For $D_B^0\le H_1$ one may use the original lifts. Lifts for $K_B\cap H_1$ commute with those original lifts on $U$.

**Proof.**

By normality and commutation with $C$ a solution $x\rho(g)c=y$ sends the span to the required span. The projective action on subspaces modulo $C^\times$ is genuine and the spans are $D_B^0$-invariant. Compute them by linear closure. Enumerate $H/D_B^0$ using [bounds](#5_positions/11_rows::lem::bounds), and for each choice use [unit_test](2_lifts.md#5_positions/2_lifts::lem::unit_test) with a one-dimensional auxiliary space. Merge successes and take the full preimage. This gives also the source group when nonempty.

Restrict the subalgebra preserving $U$ to $U$. Its units lift by [units](2_lifts.md#5_positions/2_lifts::lem::units) with [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost), and a preserving element invertible in $C$ has preserving inverse by dimension. For $g\in H_1$ pick a correcting unit $c_g$ and use $s(g)=(\rho(g)c_g)|_U$. The full matrix normalizes $C$ and preserves $U$, so the restriction normalizes $A_0$. At a common label any two choices differ by an $A_0$-unit. Products have this same property, including the scalar discrepancies. These are exactly the relations in [lifts](2_lifts.md#5_positions/2_lifts::def::lifts). The final commutation follows from the definition of $D_B^0$ and the commutation of $C$ with the original action. $\blacksquare$

---

<a id="5_positions/11_rows::def::rows"></a>`def::rows` << [def::comparison](#5_positions/11_rows::def::comparison), [5_positions/2_lifts::def::lifts](2_lifts.md#5_positions/2_lifts::def::lifts)

**Definition (Row algebras and the batch condition).**
For every row $\xi$ put
$$
      L_\xi=(H_1)_\xi\cap K_B,\qquad
      A_\xi=\sum_{l\in L_\xi}s(l)A_0 .
$$
Use the aligned lifts from [corrected](#5_positions/11_rows::lem::corrected). The batch condition consists of the preliminary match and all the equations
$$
                    (xA_\xi)s(g)=zA_{\xi^g},\qquad g\in H_1 .
$$
For the source condition take $z=x$. The action on the ordered family of submodules, including its row indices, is genuine. Indeed conjugation carries $L_\xi$ to $L_{\xi^g}$ and $A_\xi$ to $A_{\xi^g}$. A discrepancy in $A_0^\times$ fixes every submodule of each row algebra setwise.

---

<a id="5_positions/11_rows::lem::row_image"></a>`lem::row_image` << [def::rows](#5_positions/11_rows::def::rows), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named)

**Lemma (One row on the complement).**
Every actual solution satisfies the batch condition. For a reachable ordered row pair $(\xi,\gamma)$ move the target back by a row transporter. The remaining comparison is between cyclic $A_\xi$-submodules with label group
$$
                         E=(H_1)_\xi/L_\xi
$$
in the complementary product. Its lifts normalize $A_\xi$ and multiply modulo $A_\xi^\times$. The image $R$ of $D_B^0$ is normal in $E$, acts trivially on the simple block labels and centers of $A_\xi/\operatorname{rad} A_\xi$, and $E/R$ is a section of $H/D_B^0$.

**Proof.**

1. **Alignment.** Apply [lifts](2_lifts.md#5_positions/2_lifts::def::lifts) to $A_0$. Each $A_\xi$ is an algebra, built by closure under $A_0$ and the generator lifts for $L_\xi$. For a solution the map carrying $x$ to $z$ restricts to the chosen lift times an $A_0$-unit. This proves the equations. If $h$ carries $\xi$ to $\gamma$, the comparison for $g\in(H_1)_\xi$ is between $xA_\xi$ and $(zA_\gamma)s(h)^{-1}=(zs(h)^{-1})A_\xi$. Append $h$ afterwards.

2. **Descent.** The kernel on the complement is exactly $L_\xi$ in this row stabilizer. Its lifts are units of $A_\xi$, fixing all its submodules. Thus the action on submodules passes to $E$, with the indicated unit ambiguity on individual matrices. The group $D_B^0$ fixes all rows and is contained in $H_1$. Its original lifts on $U$ commute with the generators of $A_\xi$ by [corrected](#5_positions/11_rows::lem::corrected). Any other lift differs by an inner change, so $R$ fixes the labels and centers. Finally $E/R$ is a quotient of $(H_1)_\xi/D_B^0$. These statements persist after restricting $E$, replacing $R$ by the corresponding intersection. $\blacksquare$

---

## Computing a row comparison

<a id="5_positions/11_rows::lem::blocks"></a>`lem::blocks` << [def::rows](#5_positions/11_rows::def::rows), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named)

**Lemma (Semisimple comparison modulo units).**
Use $A=A_\xi$ and $I=\operatorname{rad} A$. On an invariant subquotient annihilated by $I$ compare two submodules which each embed, as modules, in a cyclic semisimple $A/I$-module. Use a current subgroup of $E$ from [row_image](#5_positions/11_rows::lem::row_image). If the subquotient has prime dimension $m_0$, the required cyclic comparisons under complementary subgroups have individual prime dimensions at most $m_0$ and satisfy
$$
                       \sum_{\rm calls}m_{\rm child}^2
                              \le 2^{2b(B)}m_0^2 .
$$
Only polynomial work in the data and $2^{u(B)}$ is needed besides these calls.

**Proof.**

1. **The coordinates in a block.** Use [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) for $A/I$. In a component $\operatorname{Mat}_e(K)$ of multiplicity $c$, the module is the space of $c$ by $e$ arrays. Its prime dimension is $u=ce[K:\mathbb F_p]$. Matrix units show that a submodule consists precisely of the arrays with columns in a prescribed subspace of $K^c$. For each submodule being matched that subspace has dimension at most $e$, because a cyclic module in this block is generated by one array with $e$ columns. This is invariant under module embedding by the multiplicity of the simple row module.

2. **Removing inner changes.** The normalizing lifts give isomorphisms between matched matrix blocks and between their centers, fixing $F$. After the center identification a matrix algebra isomorphism is inner. To see this, take a nonzero vector in the image of the first diagonal idempotent on the natural column module and transport it by the images of the other first-column matrix units. The resulting basis intertwines all matrix units. Correct by the corresponding right unit. An intertwining map on the arrays now commutes with every right matrix unit, so it is the same linear map on each column.

   This gives a projective map on column spaces after a center identification. A change of inner correction preserving the matrix units is scalar. A change in the lift by an algebra unit is absorbed into the right correction. Composition therefore gives an actual projective representation on the multiplicity space of the block and center stabilizer. In particular that representation has scalar discrepancies, as required by [named](9_named.md#5_positions/9_named::def::named).

3. **Which comparisons are needed.** For each ordered pair of occurring blocks enumerate the possible center identifications. Reject impossible parameters for an arrow, including unequal multiplicities, block sizes or subspace ranks. The image on block labels and centers is obtained from the listed quotient by $R$ in [row_image](#5_positions/11_rows::lem::row_image).

   If any identification exists all form a coset of the image of the source block stabilizer on its center. This is a cyclic group of field automorphisms over $F$. Its generator lifts to an element of the corresponding subgroup of $E/R$, so its order is at most $2^{2b(B)}$ by [bounds](#5_positions/11_rows::lem::bounds). An element of a quotient has order dividing that of any lift.

   For each such choice take a transporter to move the target back, including its field identification. On the block and center stabilizer compare the two column spaces in the resulting projective action by [stack](9_named.md#5_positions/9_named::lem::stack) with scalar field $K$. For subspace rank $j\le e$ the new prime dimension is $cj[K:\mathbb F_p]\le u$. Store the full coset for that arrow, restoring the transporter. Zero ranks give a direct test.

4. **Combining without further calls.** For each element of the quotient by $R$ in the current group its block and center arrows are prescribed. Intersect its coset with the stored answers for those arrows by [operations](9_named.md#5_positions/9_named::lem::operations). Merge over these quotient values. This is the desired coset because we have imposed equality on all blocks under the genuine submodule action. The enumeration combines answers already obtained. It makes no further cyclic comparisons.

   Write $u_i'$ for the prime dimensions of the occurring blocks. A matched pair has equal dimensions, and its squared charge before counting center choices is bounded by $u_i'u_j'$. Thus summing over ordered pairs and identifications costs at most $2^{2b(B)}(\sum_i u_i')^2$. By [bounds](#5_positions/11_rows::lem::bounds) all quotient scans use at most $2^{2u(B)}$ choices. This proves both estimates. $\blacksquare$

---

<a id="5_positions/11_rows::thm::row"></a>`thm::row` << [def::rows](#5_positions/11_rows::def::rows), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Theorem (Squared charge for one ordered pair).**
At a cyclic comparison of prime dimension $m$, the batch condition can be computed by cyclic comparisons on complementary subgroups. For one ordered row pair each child has prime dimension at most $m$ and
$$
                    \sum_{\rm children}m_{\rm child}^2
                           \le 5\cdot2^{2b(B)}m^2 .
$$
For a family of $R_0$ rows the remaining work is $2^{O(u(B))}(R_0 N)^{O(1)}$. The result is one coset or emptiness on the original group.

**Proof.**

1. **Cyclic intersections.** Use [corrected](#5_positions/11_rows::lem::corrected) and [row_image](#5_positions/11_rows::lem::row_image). For an aligned row write $A=A_\xi$, $I=\operatorname{rad} A$. Compare the two cyclic submodules in the growing quotients $U/UI^j$, starting with the zero quotient. In the next quotient put $B_0=UI^j/UI^{j+1}$. It is killed by $I$. After aligning the preceding images let $X,Y$ be the two current cyclic submodules and
   $$
                Z=X+B_0=Y+B_0,\qquad
                T=ZI\cap B_0=XI\cap B_0=YI\cap B_0 .
   $$
   The current subgroup preserves $Z$ and $T$, since the lifts normalize $A$ and its radical. We have $T\le X\cap Y$. Compare $(X\cap B_0)/T$ and $(Y\cap B_0)/T$ in $B_0/T$. The first embeds in the cyclic semisimple module $X/XI$ since the kernel on $X\cap B_0$ is exactly $T$. The other has the same property. Use [blocks](#5_positions/11_rows::lem::blocks).

2. **Sections.** After the second alignment put $B_1=X\cap B_0=Y\cap B_0$. In the exact sequence
   $$
     0\longrightarrow B_0/B_1\longrightarrow Z/B_1
                         \longrightarrow Z/B_0\longrightarrow 0
   $$
   the images of $X,Y$ determine $A$-linear sections by inverting their projections. Conjugating a section by one lift on the two spaces preserves $A$-linearity, since both actions twist by the same automorphism of $A$. A unit of $A$ has trivial effect on every such section by linearity over $A$. Thus this is a genuine affine action of the current label group. Comparing the sections gives exactly equality of $X,Y$, since both contain $B_1$.

   Take one section as origin. The space of differences is $\operatorname{Hom}_A(Z/B_0,B_0/B_1)$, obtained by linear equations. Evaluation on a generator of the cyclic $Z/B_0$ is injective. Its prime dimension $h$ is thus at most the prime dimension $m_j$ of $B_0$.

   If $h>0$, use prime coordinates and compare the lines of the two section vectors with last coordinate one, using the linearized affine action and scalar algebra. The last coordinate forces scalar one. This single cyclic child has dimension $h+1\le2m_j$. It is also at most $m$, since $h>0$ requires a nonzero $Z/B_0$ in the same quotient of $U$. For $h=0$ the two sections already coincide.

3. **Sum and assembly.** By [blocks](#5_positions/11_rows::lem::blocks) the sum of squared dimensions for one grade is at most $(2^{2b(B)}+4)m_j^2$. The sum of the $m_j$ is the prime dimension of $U$, at most $m$. This proves the bound even for adaptive restrictions. Computing the next quotient and the section maps uses the linear algebra of [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost), with unit ambiguities removed as above.

   Pull the complementary answers back to the actual row stabilizers and restore the row transporters. For each value of $H_1/D_B^0$ the image of every frame and its extra test is known. Intersect its coset with the already computed answers for the prescribed ordered row pairs using [operations](9_named.md#5_positions/9_named::lem::operations). Take the union of successful pieces as in [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). The equations of [rows](#5_positions/11_rows::def::rows) form a genuine family transporter, so the union gives exactly a coset or the empty set. Append the preliminary representative. All quotient enumerations have size at most $2^{2u(B)}$ by [bounds](#5_positions/11_rows::lem::bounds) and are local. $\blacksquare$
