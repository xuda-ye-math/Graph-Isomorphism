---
namespace: 6_auxiliary/8_prescriptions
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/1_fields.md
  - 1_forest.md
  - 2_tables.md
  - 3_representations.md
  - 6_projections.md
  - 7_descent.md
---

# Small invariant tests and a shared change of basis

Two tools let us impose operator relations gradually. The first selects a small space of operators that detects a strict algebra difference. The second extracts a proper subalgebra of the unknown change of basis while retaining all source intertwiners, even the singular ones.

## Finding an operator outside a given algebra

<a id="6_auxiliary/8_prescriptions::lem::escape"></a>`lem::escape` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (A small invariant subspace).**

Let $C,J$ be unital $F$-subalgebras with the same identity in an explicit finite-dimensional algebra, $C$ semisimple and $C\nsubseteq J$. Suppose $H\le S_s$ acts by $F$-algebra automorphisms on $C$. Write $a=\dim_F J$. In deterministic time $2^{O(s)}N^{O(1)}$ one can construct an $H$-invariant linear subspace $T\le C$, with its induced action, such that
$$
           1\in T,\qquad T\nsubseteq J,\qquad
                        \dim_F T\le2^{O(s)}a^3 .
$$
No action on $J$ or on the ambient algebra is required.

**Proof.**

1. **A missing idempotent.** For $s=0$ take the span of the identity and any element of $C$ outside $J$. Otherwise compute the simple factors and primitive central idempotents of $C$ by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). If an idempotent outside $J$ has orbit $I$, use the distinct equivariant vectors $t_i$ of [labels](3_representations.md#6_auxiliary/3_representations::cor::labels) in a module $U$ for this one orbit. Identify $i$ with its idempotent. Take the space
   $$
                     \left\{\sum_{i\in I}\phi(t_i)i:\phi\in U^*\right\}.
   $$
   The space is invariant by the dual action. Suppose it were contained in $J$. Choose a displayed element taking the value one at the missing idempotent $i_0$ and zero outside $I$. For every other $i\in I$ choose $\phi_i$ with $\phi_i(t_i)=0$ and $\phi_i(t_{i_0})=1$, possible because the two lines are distinct. Multiply the first element by the displayed elements for all these $\phi_i$.

   Multiplication is coordinatewise on the orthogonal idempotents. The product equals $i_0$, contradicting $i_0\notin J$. This is an existence proof for the span, which can be computed just by using a basis of $U^*$. Adjoin the identity and return.

2. **A missing field element.** Otherwise all these idempotents lie in $J$, so there are at most $a$ of them by linear independence. Choose $e$ with $eC\nsubseteq J$ and identify $eC$ with $\operatorname{Mat}_n(K)$. Its stabilizer has index at most $a$.

   Let $G_0$ be the kernel of the action there on $Ke$. The field image is cyclic and has order at most $2^s$ by [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian). If $Ke\nsubseteq J$, choose a field element outside $J$. It is fixed by $G_0$ and its $H$-span has dimension at most $a2^s$. Adjoin the identity.

3. **A missing implementer.** Now $Ke\subseteq J$, so $[K:F]\le a$. Each $g\in G_0$ acts on the corner by conjugation by $u_g\in\operatorname{GL}_n(K)$, determined up to scalar by [inner](7_descent.md#6_auxiliary/7_descent::lem::inner). Membership of $u_g$ in $J$ is independent of this choice. Let $R_0$ be generated inside $G_0$ by the permutations supported on at most $3\sqrt s$ letters. Use [short](1_forest.md#6_auxiliary/1_forest::cor::short) for the list and index bound.

   If one listed $u_g$ lies outside $J$, take its $H$-span and adjoin the identity. The $G_0$-translates are $K$-proportional to implementers of conjugates of $g$, by the projective product law. The support count of [short](1_forest.md#6_auxiliary/1_forest::cor::short) bounds the number of such conjugates by $2^{O(s)}$. This gives $F$-dimension at most $2^{O(s)}a$ before passing to the at most $a2^s$ cosets of $G_0$.

4. **All short implementers are present.** In this case $u_g\in J$ for all $g\in R_0$. Inverses in the finite corner group are positive powers, and all corner scalars belong to $J$. Choose any $z\in eC$ outside $J$. The $R_0$-orbit belongs to the span of the $bzc$ for $b,c\in J$, of dimension at most $a^2$ by expanding two bases. Use $[H:R_0]\le a2^{O(s)}$ and adjoin the identity to the $H$-span.

   In both implementer cases compute spans by closing under generators. Stabilizers of idempotents and of field bases use orbit search. The bounds on the indices, support lists and all linear operations give the asserted time, without enumerating a field multiplicative group. $\blacksquare$

---

## Forcing one matrix on both sides

<a id="6_auxiliary/8_prescriptions::def::anchor"></a>`def::anchor` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Definition (Identity coordinate and relaxation).**

Let $C=\operatorname{Mat}_p(F)$ act on both sides of $V$, with commuting unital actions $vL_b=bv$ and $vR_a=va$. Let $\rho$ be a genuine right action of $H\le S_s$ commuting with both. An identity coordinate is a linear map $\lambda:V\to C$ such that
$$
     \lambda(bva)=b\lambda(v)a,\qquad
     \lambda(v\rho(h))=\lambda(v),\qquad
     \lambda(x)=\lambda(y)=1 .
$$
We seek pairs $(h,S)$ satisfying $S^{-1}(x\rho(h))S=y$ with $S\in C^\times$. The source equation uses $x$ in place of $y$.

A full relaxation gives a subgroup of $H\times C^\times$ projecting onto $H$ and containing all source solutions, and a right coset of that subgroup containing all target solutions. Supply lifts of the generators and a target lift at the identity. The kernel is $\{1\}\times D^\times$ for a specified unital $D\le C$, normalized by all source lifts. Require $D$ to contain every $a$ with $xa=ax$, including singular matrices.

---

<a id="6_auxiliary/8_prescriptions::thm::anchor"></a>`thm::anchor` << [def::anchor](#6_auxiliary/8_prescriptions::def::anchor), [6_auxiliary/1_forest::def::normal](1_forest.md#6_auxiliary/1_forest::def::normal)

**Theorem (A proper relaxation from an identity coordinate).**

Suppose $H$ is normalized with $\delta=1/12$. One can reject, return a proper coset of labels containing all solutions, or give a full relaxation with $D<C$. The sole exception returns all pairs when they actually solve both equations. There is at most one recursive restriction, for a known non-full two-unit instance on at most $2s/3$ letters, with genuine lifts over $F$ and dimension at most $m=\dim_F V$. All other work is polynomial.

**Proof.**

1. **The inverse condition.** A two-unit witness $b(x\rho(h))a=y$ satisfies $ba=1$ by $\lambda$. Thus $S=a=b^{-1}$, and $S\mapsto L_{S^{-1}}$ is multiplicative. If all generator actions are scalar, each is the identity by $\lambda(x)=1$. Use [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) at the identity and the algebra $D=\{a:xa=ax\}$. This gives the exact answer with trivial source lifts. When $D=C$ and a target witness exists, $y=x$ and all pairs work.

2. **Two tests in the same unknown.** Otherwise choose the strict split of [descent](7_descent.md#6_auxiliary/7_descent::thm::descent) for the right and left multiplication algebras. With $X,Y$ the two sides, put

   $$
       U=\langle R_C,\rho(X)\rangle_F,\qquad
       T=\langle L_C,\rho(Y)\rangle_F,\qquad
       M=xU\cap xT,\qquad \dim M<m .
   $$
   For $h=(\sigma,\tau)$ impose separately
   $$
       (xT)\rho(\sigma)R_S=yT,\qquad
       (xU)\rho(\tau)L_{S^{-1}}=yU .
   $$
   They are necessary by commutation. Use the two-unit tests and the first failure procedure of [project](6_projections.md#6_auxiliary/6_projections::lem::project). Keep actual source lifts and identity target passes when both projections are full.

3. **Detecting a proper kernel algebra.** The two source kernels in the variable $S$ are given by the units of
   $$
       D_1=\{a\in C:xR_a\in M\},\qquad
       D_2=\{b\in C:xL_b\in M\}.
   $$
   Indeed the first membership means $(xT)R_a\subseteq xT$, and the second means $(xU)L_b\subseteq xU$. Inclusion becomes equality for invertible matrices and inverses then preserve the same subspace. Each algebra contains all $a$ with $xR_a=xL_a$.

   If one is proper, retain its test alone with arbitrary omitted labels. It gives the required subgroup and target coset by subspace transport. Source lifts normalize the algebra itself since conjugating a subspace-preserving endomorphism by a stabilizing bijection preserves that condition, and the retained permutation action commutes with the coefficients. This applies even when the kernel units do not span the algebra.

   In particular, the successful tests can be represented without computing generators of $D_i^\times$. For each permutation generator save one witnessing matrix, fill in the omitted permutation factors freely, and keep the linear equations defining the kernel algebra. Two witnesses over the same label differ by a kernel unit. Together with one identity-label target pass this describes both the source subgroup and its target coset.

4. **A strict reduction if both are full.** If $D_1=D_2=C$, every coefficient unit preserves the source subspace in its own test. For the first test an identity target pass gives $(xT)R_S=yT$, so $xT=yT$. Similarly $xU=yU$, and $y$ lies in $M$. For a source pass $(xT)\rho(\sigma)R_S=xT$, multiply by $R_S^{-1}$ to get $(xT)\rho(\sigma)=xT$. This holds for every $\sigma\in X$. The other test gives invariance of $xU$ under $\rho(Y)$.

   Hence $xT$ is stable under $U$ and $xU$ under $T$. Both contain $x$, so
   $$
                            M=xT=xU .
   $$
   Restrict $V$, the two actions, $\rho$ and $\lambda$ to $M$. All equations, including those for singular source intertwiners, are unchanged on $x,y$. This strictly lowers dimension. At most $m$ such reductions are possible, with fresh bases over the original field and one terminating request at the first failure. $\blacksquare$

---

<a id="6_auxiliary/8_prescriptions::cor::operators"></a>`cor::operators` << [def::anchor](#6_auxiliary/8_prescriptions::def::anchor), [6_auxiliary/1_forest::def::normal](1_forest.md#6_auxiliary/1_forest::def::normal)

**Corollary (Operator equations).**

For linear maps $\varepsilon,\varepsilon':D_0\to C$ on a genuine $H$-module of dimension $a$, with a common fixed vector evaluating to the identity, the equations
$$
                        \varepsilon(v)S=S\varepsilon'(v^h)
$$
admit [anchor](#6_auxiliary/8_prescriptions::thm::anchor) under its group hypothesis with $m=ap^2$.

**Proof.**

Take $V=\operatorname{Hom}_F(D_0,C)$ with pointwise multiplications, $x=\varepsilon$, $y=\varepsilon'$, and $(z\rho(h))(v)=z(v^{h^{-1}})$. Evaluation at the fixed vector is the required identity coordinate. Substitute $v^h$ for $v$ in the resulting conjugation equation. $\blacksquare$
