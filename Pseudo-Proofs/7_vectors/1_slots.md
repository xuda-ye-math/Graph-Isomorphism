---
namespace: 7_vectors/1_slots
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../3_algebra/1_fields.md
---

# Chief factors and tensor coordinates

We will solve affine transport relative to intersection in short wreath products. First consider a simple linear module. Centers split the space until successive centralizers give tensor coordinates on each leaf.

## Splitting and field degrees

<a id="7_vectors/1_slots::def::transport_data"></a>`def::transport_data` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Definition (Relative vector transport).**
Let $G\in\widehat\Gamma_d$ be a permutation quotient. For a section $H$ of $G$ seek all $h\in H$ taking one specified vector to another under a given action. Return the empty set or a right coset of the source stabilizer. Use the input measure $N$ from [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes) including the characteristic $p$ by value. Write $\eta=\eta_d$ for the bound of [parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters). We count compatible tables over sections of $G$ and their rows before substituting the algorithm for short requests. We bound the work and the length of the written data separately.

---

<a id="7_vectors/1_slots::def::chief_algebras"></a>`def::chief_algebras` << [def::transport_data](#7_vectors/1_slots::def::transport_data)

**Definition (Chief algebras).**
Let $V$ be an absolutely simple module for $H$ over a finite field $E$ and put $m=\dim_E V$. Write $\rho$ for the linear action. For a chief series of $H$, with each $N_i$ normal in $H$ and each quotient minimal normal in $H/N_{i-1}$, set

$$
 \begin{aligned}
      &1=N_0<N_1<\cdots<N_c=H,\qquad M_i=N_i/N_{i-1},\\
      &A_i=\operatorname{span}_E\{\rho(x):x\in N_i\}
             \ \subseteq\operatorname{End}_E(V).
 \end{aligned}
$$

Call the node homogeneous when every $A_i$ has center $E$. A simple module initially given over the prime field can be put into the required absolutely simple form by passing to its endomorphism field via [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). This changes coordinates on the same underlying space and leaves the transport question unchanged.

To see the last assertion, take the algebra spanned by the original group on the simple prime-field module. Its radical kills the simple module and the action of the algebra is faithful, so the radical is zero. Exactly one simple algebra block can act, again by simplicity and faithfulness. In matrix coordinates its commutant is the field of scalars $E$, and the algebra on the natural $E$-space is the full endomorphism algebra. It stays full after extending $E$, which is the required absolute simplicity. A generator still takes $x$ to $y$ exactly when it did in the original coordinates.

---

<a id="7_vectors/1_slots::lem::chief_split"></a>`lem::chief_split` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Splitting at a nonscalar center).**
The algebras $A_i$ are semisimple, with $A_0=E$ and $A_c=\operatorname{End}_E(V)$. At a nonhomogeneous node there is some $z\ge 2$ such that vector transport reduces to at most $z^2$ instances for absolutely simple modules of dimension $m/z$, followed by one compatible table. The extension of $E$ needed for the children has degree at most $z$.

**Proof.**

1. **Locating the split.** Compute the chief series and the action algebras by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) and [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). Translates of a simple $N_i$-submodule are simple and span $V$ by irreducibility, since $N_i$ is normal. Thus $V$ is semisimple on restriction. The radical of the algebra $A_i$ annihilates this faithful module, so the radical vanishes. The assertions about the endpoints follow from the trivial action and absolute simplicity, respectively.

2. **Central summands.** Take the first $i$ with $z=\dim_E Z(A_i)>1$. The primitive idempotents of the center over $E$ are permuted transitively by $H$, since the image of an orbit sum is an invariant subspace. Thus all the field factors of the center are isomorphic over $E$. Use any one as a splitting field $D$ for the center. Its degree over $E$ is at most $z$. Over $D$ the center is a product of $z$ copies of $D$. Compute the primitive idempotents again after extension using [field_factors](../3_algebra/1_fields.md#3_algebra/1_fields::lem::field_factors). Their images give

   $$
                       V_D=\bigoplus_{\lambda\in\Lambda} V_\lambda,
                       \qquad |\Lambda|=z.
   $$

   The action on these summands is still transitive by absolute simplicity. Their dimensions are $m/z$. Each is absolutely simple for the subgroup $H_\lambda$ stabilizing it. Indeed, over the algebraic closure, a nonzero proper submodule for this stabilizer would give a well-defined submodule in each translated summand. Their direct sum would contradict absolute simplicity.

   For the field and dimension calculation, suppose there were $t$ central field factors before extending scalars, each of degree $e$ over $E$. Thus $z=te$. Each such field splits over $D$ into $e$ copies of $D$ because finite fields are separable and the conjugate roots all lie in the same field of size $|E|^e$. Hence there are $z$ summands after the extension, even when the original center had just one field factor.

   In the stabilizer argument, if $U\subseteq V_\lambda$ is invariant under $H_\lambda$ and $\lambda^g=\lambda^{g'}$, then $gg'^{-1}\in H_\lambda$, so $U\rho(g)=U\rho(g')$. The direct sum of these translates over $\Lambda$ is well defined, nonzero and proper if $U$ is. The argument works after every further scalar extension.

3. **The entry table.** For a source $x$ and target $y$ form the entries

   $$
    T_{\lambda\mu}=\{h\in H:\lambda^h=\mu,\ x_\lambda\rho(h)=y_\mu\}.
   $$

   If $t$ takes $\lambda$ to $\mu$, every candidate is $k t$ with $k\in H_\lambda$. Solve

   $$
                x_\lambda\rho(k)=y_\mu\rho(t)^{-1}
                     \quad\text{in }V_\lambda
   $$

   recursively and multiply the answer by $t$. Composition, inversion and the required movements give compatible entries. Submit this one table on $z$ rows in the current group. Every element returned satisfies all component equalities simultaneously. Their direct sum is exactly $x\rho(h)=y$ in $V_D$, which is equivalent to the equality over $E$ by injectivity of scalar extension. $\blacksquare$

---

<a id="7_vectors/1_slots::cor::split_cost"></a>`cor::split_cost` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras)

**Corollary (Dimension control on the branch).**
The entire splitting recursion has at most $2m^3$ nodes from a root of dimension $m$. The current field degree over the prime field times the current module dimension never increases.

**Proof.**

At a split, the sum of the cubes of child dimensions is at most

$$
                         z^2(m/z)^3=m^3/z\le m^3/2.
$$

Summing the geometric series proves the node bound. By [chief_split](#7_vectors/1_slots::lem::chief_split) the field degree increases by at most $z$ while the dimension decreases by that factor. $\blacksquare$

---

## Projective tensor factors

<a id="7_vectors/1_slots::lem::tensor_factors"></a>`lem::tensor_factors` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras)

**Lemma (Successive centralizers).**
At a homogeneous node put $B_i=C_{A_i}(A_{i-1})$. One can compute spaces $X_i$ with $d_i=\dim_E X_i$ and identifications

$$
 \begin{aligned}
     A_i&=A_{i-1}\otimes_E B_i,\qquad B_i=\operatorname{End}_E(X_i),\\
     V&=\bigotimes_i X_i,\qquad \prod_i d_i=m .
 \end{aligned}
$$

There are computable projective actions $h\mapsto[P_i(h)]$ on $X_i$ satisfying $[\rho(h)]=[\bigotimes_i P_i(h)]$, with brackets denoting equality up to a nonzero scalar.

**Proof.**

1. **Evaluation.** All the $A_i$ are full matrix algebras over $E$ by [chief_split](#7_vectors/1_slots::lem::chief_split) and the structure of semisimple algebras over finite fields. For each $i$ take a simple $A_i$-module $Y_i$ inside $V$, with $Y_0$ a line and $Y_c=V$. These can be found using [module_factors](../3_algebra/1_fields.md#3_algebra/1_fields::prop::module_factors). The restriction of $Y_i$ to $A_{i-1}$ is a direct sum of copies of its natural module $Y_{i-1}$. Put

   $$
    X_i=\operatorname{Hom}_{A_{i-1}}(Y_{i-1},Y_i).
   $$

   The evaluation map $y\otimes f\mapsto f(y)$ identifies $Y_{i-1}\otimes_E X_i$ with $Y_i$. The centralizer of $A_{i-1}$ on $Y_i$ consists precisely of all endomorphisms on the multiplicity space $X_i$. Since $A_i$ is the full endomorphism algebra on $Y_i$, this proves the algebra decomposition via multiplication. Iterating the evaluations gives the asserted coordinates on $V$.

   For example, after identifying the restriction with $q$ copies of $Y_{i-1}$, a module map from $Y_{i-1}$ is a list of $q$ scalars since the endomorphism ring of the natural module is $E$. Evaluation against the $q$ coordinate inclusions then gives each copy separately. Thus $d_i=q$ and $\dim_E Y_i=d_i\dim_E Y_{i-1}$. Iterating this equality gives the product bound without enumerating any group.

2. **Intertwining operators.** The group $H$ normalizes each $A_i$, hence each $B_i$. Every $E$-algebra automorphism of a full matrix algebra is implemented by conjugation on its natural module. Indeed the module twisted by the automorphism is another simple module, hence isomorphic to the natural one.

   A nonzero intertwiner is invertible and unique up to scalar. Solve the intertwining equations for each generator to find $P_i(h)$ implementing the action on $B_i$. Uniqueness gives a homomorphism to the projective group. The proposed tensor product acts on every $B_i$ by exactly the same conjugation as $\rho(h)$. Since these algebras generate the full matrix algebra on $V$, the two actions differ by a scalar. $\blacksquare$

---

<a id="7_vectors/1_slots::lem::projective_section"></a>`lem::projective_section` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras)

**Lemma (An active chief factor).**
In the coordinates of [tensor_factors](#7_vectors/1_slots::lem::tensor_factors), suppose $d_i>1$. The chief factor $M_i$ embeds projectively on $X_i$ with lifts spanning $B_i$. Conjugation by $H$ on $M_i$ is realized by the projective action on $X_i$.

1. If $M_i$ is nonabelian, the projective action of $H$ on $X_i$ factors through $H/C_H(M_i)$, and $d_i^2\le |M_i|$.
2. If $M_i$ is elementary abelian of exponent $r$, then $r\ne p$, $r\mid |E|-1$ and $|M_i|=d_i^2$. The scalar commutators of the lifts define a nondegenerate alternating bicharacter.

**Proof.**

For $x\in N_i$, conjugation by $\rho(x)$ on $A_{i-1}$ is inner. Thus $\rho(x)=a_x b_x$ with $a_x\in A_{i-1}^\times$ and $b_x\in B_i^\times$, unique up to mutually inverse scalars. The span of the $b_x$ is $B_i$ because the $\rho(x)$ span $A_{i-1}\otimes B_i$.

The map $x\mapsto[b_x]$ is a homomorphism by commutation of the two algebras and uniqueness. It kills $N_{i-1}$ and respects conjugation by $H$. Its kernel on $M_i$ is therefore trivial by minimal normality and the spanning property with $d_i>1$.

A different representative of $x N_{i-1}$ changes only the $A_{i-1}$ factor and a possible scalar in $b_x$. Thus a class determines one projective matrix. If every class acted trivially, the span of the $b_x$ would have dimension one. This is excluded by $\dim_E B_i=d_i^2>1$.

1. **Perfect case.**
   Each element centralizing $M_i$ in $H$ conjugates each $b_x$ to a scalar multiple of itself. The multipliers depend only on the classes in $M_i$ and multiply under products, so they form a character of the perfect group $M_i$. They are all one. The lifts span $B_i$, so the projective action of that centralizer is trivial. One lift per class suffices to span the $d_i^2$-dimensional matrix algebra, proving the inequality.

2. **Elementary abelian case.**
   All commutators are scalar. They give an alternating bicharacter $c$ since commutators are multiplicative in each variable when central. Its radical is zero, since a lift commuting with the spanning family is scalar and the projective representation is faithful. The values are $r$-th roots of unity and some are nonidentity. Thus $r\mid |E|-1$ and in particular $r\ne p$.

   For distinct $x,y\in M_i$, nondegeneracy gives some $z$ with $c(x,z)\ne c(y,z)$. Hence conjugation by a lift of $z$ has different eigenvalues on the lifts of $x,y$. For independence, in a shortest nonzero dependence apply such a conjugation and subtract the original relation times one of the two eigenvalues. One chosen term disappears and the other remains, a contradiction. The $|M_i|$ lifts therefore form a basis of $B_i$, giving $|M_i|=d_i^2$. $\blacksquare$

---

<a id="7_vectors/1_slots::prop::simple_slots"></a>`prop::simple_slots` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras), [def::transport_data](#7_vectors/1_slots::def::transport_data)

**Proposition (Individual nonabelian tensor factors).**
Suppose $d_i>1$ in [tensor_factors](#7_vectors/1_slots::lem::tensor_factors) and $M_i$ is a nonabelian chief factor $T_1\times\cdots\times T_r$ with $T_j\simeq T$. One can construct tensor coordinates

$$
       X_i=\bigotimes_{j=1}^r X_{ij},
       \qquad 2\le\dim_E X_{ij}\le\sqrt{|T|}.
$$

The group $H$ permutes these positions transitively. After identifying their spaces by chosen transporters, every transition map up to scalar comes from the same projective group of order at most $2^{2\eta}$. The total number of positions over all such chief factors is at most $\log m$.

**Proof.**

1. **Projective factors.** Start from [projective_section](#7_vectors/1_slots::lem::projective_section). The lifts of distinct simple factors commute. Indeed for any lift of one factor the scalar commutators with the other give a character of a perfect group. Let $B_{ij}$ be the span of the lifts of $T_j$ inside $B_i$. These pairwise commuting unital algebras generate $B_i$.

   The radical of any one $B_{ij}$ multiplied by the other algebras spans a nilpotent ideal of $B_i$. It is therefore zero and contains the original radical. The center of $B_{ij}$ lies in the center of $B_i$ since it commutes with every generating algebra. Thus each $B_{ij}$ is a full matrix algebra over $E$. Their tensor product is simple, and multiplication maps it onto $B_i$, so this map is an isomorphism.

   The natural module of $B_i$ is therefore the tensor product of their natural modules. Projective faithfulness gives the lower bound on each dimension. The spanning set of at most $|T|$ lifts gives the upper bound. Multiplication of dimensions over all active factors proves the bound on the number of positions.

2. **Computing coordinates.** To compute the coordinates, use the simple factors with conjugation maps from [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). For each $T_j$ take its preimage in $N_i$. Its matrices span $A_{i-1}\otimes B_{ij}$ because each class representative may be multiplied by any element of $N_{i-1}$ and these elements span $A_{i-1}$.

   More explicitly, fix a lift $x$ of a class and write $\rho(x)=a_x b_x$. The span of $\rho(n x)$ as $n$ varies in $N_{i-1}$ is $A_{i-1} a_x b_x=A_{i-1} b_x$. Summing these spans over the classes of $T_j$ gives the claimed tensor product. Computationally the span is obtained by algebra closure on generators of the preimage. It does not require listing $T_j$.

   Take the centralizer of $A_{i-1}$ inside that span. It is $B_{ij}$. A matrix realization and one intertwiner of simple $B_i$-modules give the stated coordinates by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost).

3. **Transitivity and size.** The positions form a single orbit since an orbit product inside $M_i$ is normal in $H/N_{i-1}$. Choose elements of $H$ taking position one to each position. Their conjugation maps identify the matrix algebras, and the resulting maps on natural modules are determined up to scalar. A transition from one position to another, composed with the fixed identifications at its two ends, is induced by the stabilizer of position one. In that stabilizer, an element inducing the identity automorphism of $T_1$ acts projectively trivially on $X_{i1}$ by the same character argument as in [projective_section](#7_vectors/1_slots::lem::projective_section).

   Consequently the local projective group has order at most $|\operatorname{Aut}(T)|\le |T|^2\le 2^{2\eta}$ by two-generation of finite nonabelian simple groups<sup>[GK](../references.md#references::ref::GK)</sup>. Obtain generators of the image by evaluating the stabilizer generators. An explicit list, when needed, can be formed by multiplying generators and comparing matrices up to scalar. The tensor permutation with these local maps realizes the action up to an overall scalar, because conjugation on all the generating matrix algebras determines that action up to scalar. $\blacksquare$

---

## Elementary layers

<a id="7_vectors/1_slots::lem::isotropic_plane"></a>`lem::isotropic_plane` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras)

**Lemma (Simultaneous lines).**
At a homogeneous node over $E=\mathbb F_q$, let $M_i$ be an elementary abelian chief factor of exponent $r$ with $d_i>1$. On $X_i^{\otimes 4}$ the fourth power of the projective action of $H$ permutes a computable basis of lines over $\mathbb F_{q^r}$.

**Proof.**

1. **Isotropic subspace.** The construction uses an isotropic subspace as in the tensor-power setting of [GNW](../references.md#references::ref::GNW). Write $M=M_i$ additively, and choose lifts $B_x$ on $X_i$ for $x\in M$ as in [projective_section](#7_vectors/1_slots::lem::projective_section). Their commutators form the alternating bicharacter $c$ there. Select $\alpha,\beta\in\mathbb F_r$ with $\alpha^2+\beta^2=-1$. For odd $r$ the squares and $-1$ minus the squares each have $(r+1)/2$ elements and intersect. For $r=2$ use $1,0$.

   The subspace

   $$
            D=\{(x,y,\alpha x+\beta y,-\beta x+\alpha y):x,y\in M\}
               \ \le M^4
   $$

   is invariant under the diagonal conjugation action of $H$. For $z\in D$ form $B(z)=B_{z_1}\otimes B_{z_2}\otimes B_{z_3}\otimes B_{z_4}$. The product of the four scalar commutators for the tuples with initial pairs $(x,y)$ and $(x',y')$ is

   $$
    \begin{aligned}
    &c(x,x')c(y,y')\,
        c(\alpha x+\beta y,\alpha x'+\beta y')\,
        c(-\beta x+\alpha y,-\beta x'+\alpha y')\\
    &\qquad =
       \bigl(c(x,x')c(y,y')\bigr)^{1+\alpha^2+\beta^2}=1.
    \end{aligned}
   $$

   The mixed exponents cancel, and the remaining exponent is zero modulo $r$. Thus the operators $B(z)$ commute. They are independent since the $B_x$ form a basis of the matrix algebra. Each $B(z)$ has $r$-th power a nonzero scalar in $E$. We have $r\ne p$ and $r\mid q-1$, so

   $$
                         r(q-1)\mid q^r-1.
   $$

   Indeed $(q^r-1)/(q-1)=1+q+\cdots+q^{r-1}$ is divisible by $r$ since $q\equiv1\bmod r$. In the cyclic multiplicative group of $\mathbb F_{q^r}$ the subgroup of $r$-th powers has order $(q^r-1)/r$, a multiple of $q-1$. Hence it contains $E^\times$. If $B(z)^r=c I$, every root of $t^r-c$ lies in this extension, and the derivative is nonzero at each root.

2. **Simultaneous diagonalization.** Consequently the operators are diagonalizable over the indicated extension. In a simultaneous eigenbasis their span has dimension $|D|=|M|^2=d_i^4$, the dimension of the full diagonal algebra. Every joint eigenspace is therefore a line. The projective action of $H$ permutes these lines because it conjugates each $B(z)$ into a scalar multiple of another member of this family.

   To make the line count explicit, choose one basis for the simultaneous diagonalization. If two basis vectors had identical eigenvalues for every $B(z)$, every diagonal matrix in the span would have those two diagonal entries equal. That span would have dimension below $d_i^4$. This contradicts independence, so each joint eigenvalue list occurs once.

3. **Construction.** The entire list indexed by $M$ can be computed from representatives in $N_i$ since $|M|=d_i^2$. The lifts are obtained by the intertwining equations in [tensor_factors](#7_vectors/1_slots::lem::tensor_factors). Factor the separable polynomials and successively split the current eigenspaces by kernels, using [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). $\blacksquare$

---

<a id="7_vectors/1_slots::lem::common_field"></a>`lem::common_field` << [def::chief_algebras](#7_vectors/1_slots::def::chief_algebras), [def::transport_data](#7_vectors/1_slots::def::transport_data)

**Lemma (One field for the lines).**
All elementary lines can be constructed over one extension of $E$ of degree at most $m$.

**Proof.**
The prime exponent of each active elementary layer divides $d_i$, since its order is $d_i^2$ by [projective_section](#7_vectors/1_slots::lem::projective_section). Take the least common multiple of the exponents, or one for an empty list. This divides $\prod_i d_i=m$. Construct the extension of that degree by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). It contains every field needed by [isotropic_plane](#7_vectors/1_slots::lem::isotropic_plane). $\blacksquare$
