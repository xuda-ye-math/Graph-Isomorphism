---
namespace: 9_abelian/2_homogeneous
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../1_groups/3_services.md
  - ../2_algebra/1_fields.md
  - ../6_vectors/6_affine.md
  - ../7_height/2_linear.md
  - ../8_structure/1_matching.md
  - ../8_structure/2_layers.md
  - 1_equations.md
---

# Principal equations and homogeneous splitting

For a principal cocycle the remaining question is linear. Track the simple types of the local kernel and the original summands supporting each type. Their dimensions will bound the cost of copying the local domains.

## A homogeneous vector task

<a id="9_abelian/2_homogeneous::def::vector"></a>`def::vector` << [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available), [8_structure/1_matching::def::ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary), [8_structure/2_layers::def::potential](../8_structure/2_layers.md#8_structure/2_layers::def::potential)

**Definition (Homogeneous task V).**
Let $L$ map onto an available top $P$ with kernel $K$, and let $L$ act linearly on a finite-dimensional space $V$ over $\mathbb F_p$. Require that $K$ act faithfully and
$$
             V|_K\cong U^{\oplus l},\qquad
                 U\text{ simple of dimension }u\ge1,\quad l\ge1.
$$
For the tasks considered here require $K\in\widehat\Gamma_d$ and $u\log p\le M_0$, where $M_0$ is fixed by the initial ordinary task. The task computes the full vector transporter between specified vectors. Use potential $\varphi(K)$ when $K\ne1$ and mass $m_{\rm V}=u\log p$. A cover has one top part and one local part. A lift of trivial top fixing that local part pointwise has to be trivial in $L$. Only faithfulness of the kernel action on $V$ is assumed.

---

## Counting the original local summands

<a id="9_abelian/2_homogeneous::def::types"></a>`def::types` << [9_abelian/1_equations::def::layer](1_equations.md#9_abelian/1_equations::def::layer), [9_abelian/1_equations::def::parts](1_equations.md#9_abelian/1_equations::def::parts)

**Definition (Types and their supporters).**
In the principal case of [equation](1_equations.md#9_abelian/1_equations::prop::equation), $D$ acts linearly and simply on $V$, with local kernel $\Gamma$ over $Q_0$. Write $V=\bigoplus_\alpha V_\alpha$ for the isotypic decomposition on $\Gamma$ over $\mathbb F_p$. Let $U_\alpha$ be the corresponding simple type, and $K_\alpha$ the image of $\Gamma$ on $V_\alpha$.

An index $i$ supports $\alpha$ if $U_\alpha$ occurs in a composition series of the local layer $M_i'$ for $\Gamma$. Denote the set of these indices by $B_\alpha$.

A supporter is chosen by testing the action on a module. In particular, one original summand can support several different types, and one type can occur in several summands. We keep the full incidence relation, so that conjugation transports the supporter sets without any choice of representatives.

---

<a id="9_abelian/2_homogeneous::lem::support"></a>`lem::support` << [def::types](#9_abelian/2_homogeneous::def::types), [9_abelian/1_equations::def::layer](1_equations.md#9_abelian/1_equations::def::layer), [8_structure/1_matching::def::ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary)

**Lemma (Counting supporters).**
The types form a transitive $Q_0$-set. Write $z$ for their number. Each has the same simple dimension $u$, and $V_\alpha$ is simple for its stabilizer $D_\alpha$. The supporter sets are nonempty, computable and permuted according to the top. They have a common size $j$ satisfying
$$
       jzu\log p\le\sum_i\dim M_i'\log p,\qquad
                       u\log p\le M_0 .
$$
For every supporter $i$, $K_\alpha$ is a section of $P_i/F_i$. Also $\log|K_\alpha|\le14\eta u\log p$.

**Proof.**

1. **Simple types.** The translates of one simple $\Gamma$-submodule span $V$ by simplicity for $D$, giving semisimplicity on $\Gamma$. Conjugation permutes the types transitively. The kernel $\Gamma$ fixes each isotypic component, so the permutation action factors through $Q_0$. A proper nonzero $D_\alpha$-submodule would give a proper nonzero $D$-submodule by summing all its translates in distinct components. This proves simplicity for the stabilizer.

2. **Supporting factors.** Every type occurs in the elementary layer on restriction to $\Gamma$ since $V$ is a subquotient of that layer. Every $M_i'$ is $\Gamma$-invariant. By conjugation of composition series the support relation is transported by $D$. Compute it by [module_factors](../2_algebra/1_fields.md#2_algebra/1_fields::prop::module_factors) and [module_isomorphism](../2_algebra/1_fields.md#2_algebra/1_fields::lem::module_isomorphism) on the restrictions. For each incidence at least $u$ dimensions in that local series are used. Distinct types use different composition factors, proving the first bound. At any one supporter,

   $$
              u\log p\le\dim M_i'\log p\le \log |P_i|\le M_0.
   $$

   For the joint count fix a summand $M_i'$. Distinct supported types require distinct terms of a single composition series of that summand, even when one type occurs with high multiplicity. Thus $u\,|\{\alpha:i\in B_\alpha\}|\le\dim M_i'$. Sum over $i$. Counting the resulting incidences instead by types gives exactly $\sum_\alpha |B_\alpha|=zj$. The common cardinality follows from transitivity and equivariance of the relation.

   At such a supporter the group acting on the whole of $M_i'$ is an image of a subgroup of $P_i/F_i$ by [layer](1_equations.md#9_abelian/1_equations::def::layer). The action on the simple type therefore also factors through this projection of $\Gamma$. Its kernel equals that on all copies of the type, proving the section claim. The image acts faithfully and irreducibly in dimension $u$. Apply [primitive](../1_groups/2_sections.md#1_groups/2_sections::lem::primitive). $\blacksquare$

---

<a id="9_abelian/2_homogeneous::prop::principal"></a>`prop::principal` << [def::types](#9_abelian/2_homogeneous::def::types), [def::vector](#9_abelian/2_homogeneous::def::vector), [9_abelian/1_equations::def::preliminary](1_equations.md#9_abelian/1_equations::def::preliminary)

**Proposition (Principal children).**
For a principal equation of charge $v=\dim V\log p$, use at most $z^2$ homogeneous tasks V of mass $u\log p\le v/z$ and at most one preliminary task R of mass $zu\log p\le v$. Their kernel factors are the mutually isomorphic $K_\alpha$.

**Proof.**

1. **Component transport.** For each ordered pair of components use a transporter in $D$ to move the target back to the source. The joint image of $D_\alpha$ on the top and $V_\alpha$ maps onto $(Q_0)_\alpha$ with kernel $K_\alpha$ acting faithfully on $V_\alpha$. This is a homogeneous task by the definition of the component. Pull its vector answer back to $D_\alpha$ and restore the alignment. This computes the complete local entry.

   For example, for a movement $\alpha\mapsto\delta$ choose $t$ with this effect. For $g=k t$ we have $k\in D_\alpha$ and the new target is $y_\delta\bar t^{-1}\in V_\alpha$. The homomorphism used in this vector call is defined on $D_\alpha$. Pull back to that subgroup and multiply by $t$ on the right. Taking the top together with the component action ensures that the kernel over the induced top is precisely the affine construction's required linear image $K_\alpha$.

2. **Preliminary task.** Apply [copies](1_equations.md#9_abelian/1_equations::lem::copies) with $v_\alpha=u\log p$. The enlarged group uses the indicated coordinate images. They are mutually isomorphic by transitivity, even if a later restriction of the top loses transitivity. The charge bounds follow from $\dim V\ge zu$. Each such group acts faithfully on the single simple type and has the support described in [support](#9_abelian/2_homogeneous::lem::support). $\blacksquare$

---

## A cyclic subgroup or a split

<a id="9_abelian/2_homogeneous::lem::cyclic"></a>`lem::cyclic` << [def::vector](#9_abelian/2_homogeneous::def::vector), [1_groups/1_presentations::def::parameters](../1_groups/1_presentations.md#1_groups/1_presentations::def::parameters)

**Lemma (Cyclic normal subgroup or splitting subgroup).**
Suppose $L$ acts linearly on a prime-field space. Let $K\trianglelefteq L$ act faithfully and homogeneously on this space as in [vector](#9_abelian/2_homogeneous::def::vector), with simple dimension $u$ and $\eta(K)\le\eta$. For this lemma no bound on $u\log p$ in terms of $M_0$ is needed. One can find either a cyclic subgroup $A\le K$ normal in $L$ with
$$
                         \log[K:A]\le64\eta\log(u+1),
$$
or a subgroup $B\le K$ normal in $L$ such that $V|_B$ is nonhomogeneous over $\mathbb F_p$. The search uses polynomially many ordinary group and linear algebra operations on the given presentation, with $p$ counted by value.

**Proof.**

1. **An abelian subgroup.** Begin with $A=1$. Whenever a larger abelian subgroup inside $K$ normal in $L$ is found, test homogeneity there. Return it as a splitting subgroup if the test fails. Otherwise replace $A$ and restart. All these restrictions are semisimple by the translate argument on the simple $K$-module $U$. Use [field_cost](../2_algebra/1_fields.md#2_algebra/1_fields::thm::field_cost) for decompositions.

   At a homogeneous abelian subgroup the algebra $E=\mathbb F_p[A]$ on $U$ is a field, since the action is a sum of copies of one simple module for a commutative algebra. The action is faithful, so $A\le E^\times$ is cyclic. Put $D=C_K(A)$. The field automorphisms induced by $K$ give $[K:D]\le[E:\mathbb F_p]\le u$.

   Indeed $K$ acts on the algebra by conjugation since it normalizes $A$. The kernel of the resulting action on $E$ consists of the elements centralizing every generator of this algebra, hence equals $D$. The degree of $E$ divides $u$ because it acts as a field on the simple type. Neither this argument nor the following search uses the numerical limit on the original local groups.

2. **Centralizing successive layers.** Choose a minimal normal subgroup $B_j/A$ of $L/A$ inside

   $$
                   C_D(B_1\cdots B_{j-1})/A
   $$

   until this last quotient becomes trivial. Initially the available group is $D/A$. All the chosen preimages contain $A$ centrally. In $L/A$ intersect an ascending chief series with the available normal subgroup and take the first nontrivial term. Its intersection with the preceding chief term is trivial, so it embeds as a nontrivial normal subgroup of the chief factor and is minimal normal in $L/A$. Lift it to $B_j$ in $L$, using [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). If a preimage is abelian, use the enlargement above.

   If $B_j/A$ is elementary abelian and its preimage is nonabelian, commutation gives a nonzero alternating pairing into $A$. Its radical is invariant under $L$ and hence zero by minimality. Thus $Z(B_j)=A$. If $B_j/A=T_j^{r_j}$ for a nonabelian simple $T_j$, the same center equality follows from the centerless quotient. The centralizer strictly decreases in either case. There are polynomially many steps since each restart strictly increases $A$ and the remaining centralizers decrease between restarts.

   For clarity, all $B_j$ are normal in $L$ and lie in $D$, so the next available centralizer is normal in $L$ and contains $A$. It is computed as a centralizer of a normal subgroup, before quotienting by $A$. A noncentral element of the new nonabelian $B_j$ belonged to the previous centralizer but does not belong to the next one. This proves strict decrease. When $A$ increases we discard the previous list of layers and start a new centralizer computation.

   Put $B=A\prod_j B_j$ at termination. Distinct layers commute and each intersects the product of the others in $A$, by its center. We have $C_D(B)=A$. Test homogeneity on $B$ and return it on failure. In the remaining case we bound $[D:A]$.

3. **Dimensions for the elementary and nonabelian layers.** For elementary layers the joint commutator pairing is nondegenerate by orthogonality of different layers. Representatives of the distinct classes in their product modulo $A$ give simultaneous conjugation eigenvectors in $\operatorname{End}_E(U)$ with distinct characters valued in $A\le E^\times$. They are linearly independent, by applying an operator separating two characters to any shortest dependence and subtracting a scalar multiple of it. Hence

   $$
                  \prod_{j:\,B_j/A\ {\rm elementary}} |B_j/A|\le u^2 .
   $$

   In fact every chosen elementary-layer lift centralizes $A$, so it is $E$-linear. For each layer the commutators have order dividing its defining prime. A nontrivial such value forces that prime to differ from $p$, since $A$ embeds in the multiplicative group of $E$. Distinct layers commute. Their classes therefore give distinct characters also for the combined pairing, and the number of representatives is at most $(\dim_E U)^2\le u^2$.

   For the nonabelian layers restrict $U$ to $B$. The restriction is homogeneous, so each simple constituent is faithful on $B$. Its absolute constituents are Frobenius conjugate and hence faithful by the splitting argument of [tensor_degree](../7_height/2_linear.md#7_height/2_linear::lem::tensor_degree). In a central extension of a product of perfect simple groups, the perfect lifts of distinct factors commute by [perfect_lifts](../7_height/2_linear.md#7_height/2_linear::lem::perfect_lifts). They also commute with all other layers.

   On pulling back to the direct product of these lifts, the remaining layers and $A$, an absolutely simple constituent is an outer tensor product by the multiplicity-space argument of [tensor_degree](../7_height/2_linear.md#7_height/2_linear::lem::tensor_degree). Every perfect lift contributes dimension at least two. Thus

   $$
                     \sum_{j:\,B_j/A\ {\rm nonabelian}} r_j\le\log u.
   $$

4. **Automorphism costs.** On an elementary layer $D$ acts completely reducibly, since $D$ is normal in $L$ and the layer is simple for $L$. Its induced log order is at most $14\eta\log|B_j/A|$ by [primitive](../1_groups/2_sections.md#1_groups/2_sections::lem::primitive). On a nonabelian layer the permutation part costs at most $14\eta r_j$, and the automorphism coordinates cost at most $2\eta r_j$ by [GK](../references.md#references::ref::GK).

   The automorphisms induced on $B_j$ acting trivially on $B_j/A$ fix $A$ pointwise. Differences from the identity embed this kernel into $\operatorname{Hom}(B_j/A,A)$. It has order at most $|B_j/A|$ in the elementary case by cyclicity of $A$, and order one in the perfect case. Combining the bounds with $C_D(B)=A$ gives

   $$
       \log[K:A]\le(1+2(14\eta+1)+16\eta)\log u\le64\eta\log(u+1).
   $$

   Here the first $\log u$ pays for $[K:D]$. The elementary layer quotients contribute at most $(14\eta+1)\sum_j\log |B_j/A|$ over those layers, at most $2(14\eta+1)\log u$. The nonabelian ones contribute at most $16\eta\sum_j r_j\le16\eta\log u$. The map to the product of automorphism images has kernel $C_D(B)=A$, so the sum of these individual log orders is an upper bound even with dependencies.

   For $u=1$ this gives $K=A$. $\blacksquare$

---

<a id="9_abelian/2_homogeneous::def::blocks"></a>`def::blocks` << [def::vector](#9_abelian/2_homogeneous::def::vector), [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available)

**Definition (Split and two kernels).**
Given a splitting subgroup from [cyclic](#9_abelian/2_homogeneous::lem::cyclic), take a maximal proper $L$-invariant block system on the isotypic components over $B$, allowing singleton blocks. Group components within each block to get $V=\bigoplus_{j=1}^b V_j$ with $b\ge2$. Write $K_j$ and $L_j$ for block stabilizers and $K'$ for the kernel of $K$ on the blocks. Use the images
$$
               J_j=(K_j)^{V_j},\qquad R_j=(K')^{V_j}\trianglelefteq J_j.
$$
Transitivity of $K$ follows by restricting one copy of $U$ and taking the translates of a simple $B$-submodule. Thus $L$ acts primitively on this system by maximality. Orbit closure computes the system as in [blocks](../1_groups/1_presentations.md#1_groups/1_presentations::lem::blocks).

In more detail an isomorphism of $K$-modules between two copies of $U$ preserves each $B$-isotypic type. It follows that the types occurring in all of $V$ already occur in one copy. The action of $K$ is transitive on these types by simplicity of $U$ and hence on any invariant system of blocks made from them. A $K$-element fixing every block forms part of the kernel of this action. The group $K'$ of all such elements is normal in $L$ since $K$ and the block system are both $L$-invariant.

---

<a id="9_abelian/2_homogeneous::prop::split"></a>`prop::split` << [def::blocks](#9_abelian/2_homogeneous::def::blocks), [def::vector](#9_abelian/2_homogeneous::def::vector), [9_abelian/1_equations::def::preliminary](1_equations.md#9_abelian/1_equations::def::preliminary), [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available)

**Proposition (Children of a homogeneous task).**
In the cyclic case a homogeneous task is terminal. In the split case it gives at most $b^2$ vector children of simple dimension $u/b$ with kernels $J_j$ and one preliminary task of mass at most $u\log p$ with coordinates $R_j$. The pairs $(J_j,R_j)$ are transported into one another by $L$. Every child kernel factor is a section of $K$.

**Proof.**

1. **Terminal.** Use $L$ itself as the terminal top. Its subgroup $A$ is cyclic and normal, and $\log[K:A]\le64\eta\log(u+1)$ by [cyclic](#9_abelian/2_homogeneous::lem::cyclic). Apply [vector](../6_vectors/6_affine.md#6_vectors/6_affine::thm::vector) using [top](../8_structure/1_matching.md#8_structure/1_matching::lem::top) at this terminal top. This includes $K=1$.

2. **Smaller types.** In a copy of $U$ the same block decomposition occurs. Its piece at block $j$ is simple for $K_j$, since translates of a proper nonzero submodule would give a proper nonzero $K$-submodule of $U$. Transitivity gives the common dimension $u/b$. Isomorphisms between copies of $U$ preserve all the isotypic summands on $B$ and hence the same blocks. This proves homogeneity on $K_j$ with that simple dimension.

   For a movement $j\mapsto k$ choose $t\in K$ with $j^t=k$. The remaining group is $L_j$ and the target is moved back to $V_j$ by $t^{-1}$. The joint map is

   $$
       \sigma_j:L_j\longrightarrow P\times\operatorname{GL}(V_j),
          \qquad g\longmapsto(\pi(g),\bar g|_{V_j}) .
   $$

   Its image projects onto $P$. Given a lift of any top element, correct its block movement on the right by an element of the transitive kernel $K$. The kernel over $P$ in the joint image is $J_j$.

   If the smaller vector answer in $\sigma_j(L_j)$ is $C$, the required entry in $L$ is $\sigma_j^{-1}(C)t$. Here $\sigma_j^{-1}(C)$ is taken **inside the block stabilizer**. An arbitrary element of $L$ can send $V_j$ to a different space, so restriction to $V_j$ alone would not give a homomorphism from all of $L$. This computes the entire entry with its prescribed movement.

3. **Restoration.** By [primitive_kernel](../8_structure/1_matching.md#8_structure/1_matching::lem::primitive_kernel) the normal transitive group induced by $K$ on the primitive block system has log order at most $32\eta\log b$. Hence the new top $P'=L/K'$ is allowed over $P$ and controls the block action. Apply [copies](1_equations.md#9_abelian/1_equations::lem::copies) with $D=L$ and kernel $K'$ to the entries already obtained in $L$. This uses no intersection oracle in $L$.

   The actual coordinates of this task are $R_j$, each of charge $v_j=(u/b)\log p$. They may be proper subgroups of the respective $J_j$. The larger group acts faithfully on a simple type of dimension $u/b$. In particular

   $$
                    \log |R_j|\le\log |J_j|\le14\eta(u/b)\log p
   $$

   by [primitive](../1_groups/2_sections.md#1_groups/2_sections::lem::primitive). Normality of $K,K'$ in $L$ gives the transport of pairs. Each image is a section of $K$. $\blacksquare$
