---
namespace: 5_auxiliary/6_projections
imports:
  - ../1_groups/1_presentations.md
  - ../4_positions/2_lifts.md
  - 2_tables.md
---

# Two projections and their common algebra

Divide the acting letters into two independent sets. Enlarge the corrections on the omitted side to the algebra they generate together with the omitted action. A failed necessary test needs just one smaller permutation problem. If both projections are full we keep a common algebra in the original vector space. Its multiplication remembers which correction acts on which side.

## The first projection tests

<a id="5_auxiliary/6_projections::def::split"></a>`def::split` << [5_auxiliary/2_tables::def::pair](2_tables.md#5_auxiliary/2_tables::def::pair)

**Definition (Independent sides).**

Take $H=X\times Y$ on disjoint nonempty letter sets. Suppose the generator lifts on the two sides commute as matrices. Write actual pairs as $(\sigma,P)$ and $(\tau,Q)$ with
$$
        P=\rho_X(\sigma)c,\qquad Q=\rho_Y(\tau)d,\qquad
                  c\in A^\times,\quad d\in B^\times .
$$
Each set of pairs is a group, with scalar discrepancies absorbed in the units. Their matrix actions commute. The equation is $xPQ=y$ on an $m$-dimensional space $V$. Handle zero vectors by direct comparison and otherwise put
$$
         D=\langle A,\rho_X(X)\rangle_F,\qquad
         E=\langle B,\rho_Y(Y)\rangle_F .
$$
These are commuting unital algebras. They are obtained by starting with the identity and closing the span under multiplication by the algebra bases and the supplied lifts. Inverses belong by finiteness. We always keep the permutation labels with the matrices.

---

<a id="5_auxiliary/6_projections::lem::project"></a>`lem::project` << [def::split](#5_auxiliary/6_projections::def::split)

**Lemma (Separating the projections).**

A restriction follows from a failed fullness test on either side, using at most one non-full restriction request on $X$ or $Y$. When both tests pass, one can preserve the exact solution labels with an equation
$$
                       q p=u
            \quad\text{in}\quad M_0=xD\cap xE .
$$
Here $M_0$ is a computable unital algebra with identity $x$. The first images $p=xP$ multiply in order and the second images $q=xQ$ in reverse order. Both sets of allowed pairs project onto their whole permutation groups, and all these images and $u$ are units of $M_0$.

**Proof.**

1. **Independent necessary tests.** The conditions
   $$
                         (xE)P=yE,\qquad (xD)Q=yD
   $$
   follow by cross commutation and invertibility. By [units](../4_positions/2_lifts.md#4_positions/2_lifts::lem::units) they say that $xP t=y$ for some $t\in E^\times$, respectively $xQ t=y$ for some $t\in D^\times$. These are two-unit problems. Test fullness by [specified](2_tables.md#5_auxiliary/2_tables::lem::specified). On the first failure request a restriction for that non-full problem. Return rejection or pull its proper coset back by adjoining the other factor. This remains proper by surjectivity.

2. **Translation.** On full success choose identity-label passes $P_0,Q_0$ for the respective tests. Write the old matrices as $P P_0,Q Q_0$. Then
   $$
           (xE)P=xE,\qquad (xD)Q=xD,\qquad
                         xPQ=u=yQ_0^{-1}P_0^{-1}.
   $$
   Indeed $P_0\in A^\times$ and $Q_0\in B^\times$ carry $xE$ and $xD$ onto $yE$ and $yD$ respectively. Multiplying the original first condition by $P_0^{-1}$ on the right gives $(xE)P=xE$, and the other side is identical. The cross commutation gives

   $$
             x(PP_0)(QQ_0)=xPQ P_0Q_0 .
   $$

   Thus both changes of variable preserve the permutation labels. Since $Q_0$ is a unit of $E$, we have $uE=(yE)P_0^{-1}=xE$. Similarly $uD=(yD)Q_0^{-1}=xD$.

3. **Quotient multiplication.** Define
   $$
       D_*=\{a\in D:xa\in xE\},\qquad E_*=\{b\in E:xb\in xD\}.
   $$
   By commutation these are the algebras preserving $xE$ and $xD$ respectively by inclusion. Both evaluation maps have image $M_0$. If $xa=0$ with $a\in D_*$, then $(xE)a=0$, and $M_0$ is stable under $D_*$. Thus the kernel is a two-sided ideal in $D_*$. Set
   $$
                 (xa_1)(xa_2)=xa_1a_2 .
   $$
   This defines an associative algebra with identity $x$. To compute a product, solve for preimages $a_i\in D_*$ by linear equations, multiply them in $D$, and evaluate at $x$. The kernel ideal proves independence of the preimages.

   For $b\in E_*$ and $v=xa\in M_0$ we have $vb=(xb)a=(xb)v$, where the last product is in $M_0$. Thus $b$ acts on $M_0$ by **left** multiplication by $xb$. In particular $xb_1b_2=(xb_2)(xb_1)$. This gives a surjection $E_*\to M_0^{\rm op}$ and explains the reversal in $qp$.

   For an invertible $P$ of the specified form, $xP\in M_0$ implies $(xE)P\subseteq xE$, hence equality. Then both $P$ and its inverse belong to $D_*$ and the image is a unit. The second case uses $E_*$. The equalities for $u$ put it in $M_0$.

   Write $u=xa$ with $a\in D_*$. Since $(xE)a=uE=xE$, it acts injectively on $M_0$ and hence bijectively. Right multiplication by $u$ is therefore invertible, so $u$ is a unit. Now $xPQ=q p$, as claimed. $\blacksquare$

---

## Keeping earlier conditions

<a id="5_auxiliary/6_projections::def::history"></a>`def::history` << [def::split](#5_auxiliary/6_projections::def::split)

**Definition (A common history).**

Use the evaluation maps and multiplication from [project](#5_auxiliary/6_projections::lem::project). For a unital subalgebra $M\le M_0$ with $u\in M^\times$, take all original first pairs with $p=xP\in M^\times$ and all original second pairs with $q=xQ\in M^\times$. A history records this $M$, the translated target and the two sets of pairs, with full projections on $X$ and $Y$. Store one lift per permutation generator and the algebras
$$
                    A_M=xA\cap M,\qquad B_M=xB\cap M .
$$
A first lift at an arbitrary label is denoted by $p_\sigma$ in image, a second by $q_\tau$. A history is spanning if
$$
                        M=\sum_{\sigma\in X} A_M p_\sigma
                         =\sum_{\tau\in Y} q_\tau B_M .
$$

---

<a id="5_auxiliary/6_projections::lem::kernels"></a>`lem::kernels` << [def::history](#5_auxiliary/6_projections::def::history)

**Lemma (Kernel algebras).**

The permitted pairs on each side form a group. The identity-label kernels have image $A_M^\times,B_M^\times$ respectively. The corresponding lifts normalize these algebras.

**Proof.**

The first group is obtained by restricting to $D_*^\times$ and taking the preimage of $M^\times$. Its physical coefficient algebra is
$$
                  A(M)=\{a\in A:xa\in M\}\le A\cap D_* .
$$
This algebra maps onto $A_M$, surjectively on units by [lift](2_tables.md#5_auxiliary/2_tables::lem::lift). A physical matrix in the algebra and invertible on $V$ has its inverse there by finiteness. Hence the claimed kernel is exact. Each permitted $P$ normalizes $A$, belongs to $D_*^\times$ and has image in $M^\times$, so it normalizes $A(M)$ and its image normalizes $A_M$. Apply the same argument in $E_*$ with evaluation to the opposite algebra. Conjugation there uses the inverse of the image. $\blacksquare$

---

<a id="5_auxiliary/6_projections::lem::cut"></a>`lem::cut` << [def::history](#5_auxiliary/6_projections::def::history)

**Lemma (Imposing translated unit conditions).**

Let $C_1,C_2\le M$ be unital subalgebras and $v,w\in M^\times$. Suppose every solution label admits witnesses satisfying
$$
                  p\in C_1^\times v,\qquad q\in w C_2^\times .
$$
We can test the projections with these extra conditions and all earlier ones. Failure yields a restriction as in [project](#5_auxiliary/6_projections::lem::project). On full success the two image conditions become homogeneous in $C_1,C_2$, with a translated target and the same solution labels. For $C_1=C_2=C$ this gives a common history in $C$ or rejection.

**Proof.**

1. **Pullbacks.** Let $\widetilde C_1\le E_*$ be the preimage of $C_1^{\rm op}$ and $\widetilde C_2\le D_*$ the preimage of $C_2$ by evaluation. The tests are exactly
   $$
   \begin{aligned}
        x\rho_X(\sigma)c\, t&=v
                  &&(c\in A^\times,\ t\in\widetilde C_1^\times),\\
        x\rho_Y(\tau)d\, t&=w
                  &&(d\in B^\times,\ t\in\widetilde C_2^\times).
   \end{aligned}
   $$
   For the first test put $r=xt\in C_1^\times$. If the test succeeds then $xP=vt^{-1}=r^{-1}v$, by left multiplication. Conversely, if $xP=av$ for $a\in C_1^\times$, lift $a^{-1}$ to a unit of $\widetilde C_1$ by [lift](2_tables.md#5_auxiliary/2_tables::lem::lift). This unit sends $xP$ to $v$. In the second test $t$ acts on the right, so the corresponding statement is $xQ=w(xt)^{-1}\in wC_2^\times$.

   Each condition already implies membership in the earlier history because both cosets lie inside $M^\times$. Both tests use the original matrix lifts and the original coefficient on the retained side. The extra coefficient algebra belongs to the other side and commutes with these lifts.

2. **Changing origins.** Use [specified](2_tables.md#5_auxiliary/2_tables::lem::specified) for fullness, returning the first failed restriction immediately. On success take actual identity passes $P_0,Q_0$ with images $p_0,q_0$. Writing the preceding matrices as $P P_0,Q Q_0$ replaces their images by $p p_0,q_0 q$. Thus the new target is $q_0^{-1}u p_0^{-1}$ and the conditions are $p\in C_1^\times$, $q\in C_2^\times$. The transformations preserve the labels in both directions. For equal algebras reject unless the new target is in $C^\times$, then keep $C$. $\blacksquare$

---

<a id="5_auxiliary/6_projections::thm::projection"></a>`thm::projection` << [def::history](#5_auxiliary/6_projections::def::history)

**Theorem (Spanning reduction).**

For independent sides one can obtain a restriction or a spanning history with exactly the same solution labels. After any further necessary common cut as in [cut](#5_auxiliary/6_projections::lem::cut), the result is again a restriction or a spanning history inside the specified subalgebra. Throughout a run of strict descents at most one recursive restriction is requested, on a known non-full instance on $X$ or $Y$, without increasing the dimension or changing the field. All other work is polynomial in the explicit input and the supplied cut data, excluding discovery of cuts. In particular
$$
                        \dim M\le\min(m,\dim D,\dim E).
$$

**Proof.**

1. **Computing the two spans.** Start with $M_0$ from [project](#5_auxiliary/6_projections::lem::project), or with the history after a cut. Put
   $$
                D_1=\sum_{\sigma\in X} A_M p_\sigma,\qquad
                E_1=\sum_{\tau\in Y} q_\tau B_M .
   $$
   By [kernels](#5_auxiliary/6_projections::lem::kernels) these are independent of the lifts and closed under products. They contain the identity. They equal the algebras generated by the respective kernel algebras and one lift per supplied generator. Indeed inverses belong by finiteness and any two lifts over a label differ by a kernel element. Use saved matrices or apply the homogeneous tests of [cut](#5_auxiliary/6_projections::lem::cut) with $v=w=x$ and $C_1=C_2=M$ to recover generator lifts. This uses no assumption that the units span their algebra.

2. **Agreement or decrease.** For $D_1=E_1$ reject unless $u$ belongs to their common unit group. Otherwise replace $M$ by this common algebra. All permitted images and both kernel algebras are included, so the permitted pairs and both spans remain unchanged.

   If $D_1\ne E_1$, the equation $q p=u$ gives $p=q^{-1}u\in E_1^\times u$ and $q=up^{-1}\in uD_1^\times$. Use [cut](#5_auxiliary/6_projections::lem::cut) with $C_1=E_1$, $C_2=D_1$, $v=w=u$. For the identity-label passes we then have
   $$
          u p_0^{-1},q_0^{-1}\in E_1^\times,\qquad
          q_0^{-1}u,p_0^{-1}\in D_1^\times .
   $$
   Thus $q_0^{-1}u p_0^{-1}$ belongs to both unit groups, using the two entries of the first pair for $E_1$ and the two of the second for $D_1$. The new first images lie in $E_1^\times$ by the cut and in $D_1^\times$ since the previous first images and $p_0$ already belonged to that group. The second images lie in both by the reversed calculation. Conversely membership in their intersection implies both homogeneous conditions.

   Keep $D_1\cap E_1$ and repeat. This is strictly smaller than $M$ because two distinct subspaces of $M$ cannot have intersection equal to $M$.

3. **Requests and size.** The first non-full test ends the run after a single restriction request. Each successful strict descent lowers dimension, so at most $m$ are possible including span restorations. Linear equations for intersections, closures, preimages and multiplication tables use spaces of dimension at most $m^2$ and the fixed field. Test units by the regular multiplication map. The dimension bound follows from the two evaluations and $M_0\le V$ as a space.

   Every recursive side request keeps the original source, the generator matrices of that side, a target in $V$ and fresh bases of at most $m^2$ matrices per coefficient algebra. No earlier history is passed. Thus even successive switches of side need input lengths bounded by one polynomial in the original data. $\blacksquare$

---

<a id="5_auxiliary/6_projections::lem::abelian"></a>`lem::abelian` << [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation)

**Lemma (Abelian images).**

Every abelian quotient of a group on $s\ge1$ letters has order at most $2^{s-1}$. In particular its image can be enumerated in $2^{O(s)}N^{O(1)}$ time when words and equality in the image are computable in polynomial time in the explicit data and circuit lengths.

**Proof.**

1. **A nilpotent supplement.** In $G\le S_s$ choose $K$ minimal by inclusion with $KG'=G$. Every maximal subgroup of $K$ contains $K\cap G'$, since otherwise its product with this normal subgroup is $K$, contradicting minimality. Thus all maximal subgroups of $K$ are normal.

   Each Sylow subgroup $P$ of $K$ is normal. Otherwise its normalizer lies in a maximal subgroup $L\trianglelefteq K$. Sylow conjugacy inside $L$ gives $K=L N_K(P)=L$, a contradiction. Hence $K$ is a direct product of its Sylow subgroups. Every nontrivial quotient of $K$ has a nontrivial center.

2. **Counting.** A nilpotent permutation group on $s$ letters has order at most $2^{s-1}$ by induction. The trivial group suffices at $s=1$. In the intransitive case multiply the bounds on the orbit images. Otherwise a nonidentity central element of prime order $p$ has no fixed point by transitivity. Its $s/p$ cycles give an invariant partition.

   The kernel on these cycles has order at most $p^{s/p}$, since it acts by rotations on each. The quotient has order at most $2^{s/p-1}$. Their product is at most $2^{s-1}$ by $p\le2^{p-1}$. This bounds $|K|$ and hence $|G/G'|$. The estimate requires no construction of $K$. Use generator search and [words](2_tables.md#5_auxiliary/2_tables::lem::words) for the actual image. $\blacksquare$
