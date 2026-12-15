---
namespace: 6_auxiliary/15_layers
imports:
  - ../3_algebra/1_fields.md
  - 14_components.md
  - 2_tables.md
  - 6_projections.md
---

# Lifting across a radical layer

In a common algebra the second lift multiplies in reverse order. At one radical step the two copies of the residual correction algebra can have different embeddings. We keep both embeddings until a linear projection forces equality of the residual units. Only the dimension of the layer is charged to the recursive comparison.

## Preparing one layer

<a id="6_auxiliary/15_layers::def::layer"></a>`def::layer` << [6_auxiliary/6_projections::def::history](6_projections.md#6_auxiliary/6_projections::def::history)

**Definition (Lifts and congruences).**

In a spanning history use $A,B$ for its kernel image algebras in $M$, with identity now denoted by $1$. For independent lifts above $H=X\times Y$ record their image pair $(p,q)$, with product
$$
                  (p,q)(p',q')=(p p',q' q).
$$
They act by $z\mapsto q z p$. Over the identity the image set is $A^\times\times B^\times$ and each side normalizes its coefficient algebra by [kernels](6_projections.md#6_auxiliary/6_projections::lem::kernels). We seek $q p=u$ with $u\in M^\times$.

The two orders in the pair law have a useful check. For $z\in M$ one has $q'(q z p)p'=(q'q)z(pp')$. In particular the image of the source identity is $q p$. At a kernel element we will write $q=b^{-1}$, so coinciding residues of $a$ and $b$ make the product one in the residue algebra.

Put $J=\operatorname{rad} M$, $W=M/J$ and use bars for residues. Suppose all labels pass modulo $J^i$ with $i\ge1$. After aligning the target to $u\equiv1\bmod J^i$ use the subgroup $\Gamma$ of source lifts with $q p\equiv1\bmod J^i$. Write
$$
   \mathcal R=\{(a,b)\in A\times B:a-b\in J^i\},\qquad
   C=\{\bar a:(a,b)\in\mathcal R\}\le W .
$$

---

<a id="6_auxiliary/15_layers::lem::align"></a>`lem::align` << [def::layer](#6_auxiliary/15_layers::def::layer)

**Lemma (Specified congruences and alignment).**

Specified-label tests modulo $J^k$ for $k\ge1$, with witnesses, take polynomial time. One can align the target as in [layer](#6_auxiliary/15_layers::def::layer), find lifts of the generators in $\Gamma$, and realize every first kernel residue in $C^\times$.

**Proof.**

1. **A fixed label.** Choose independent lifts with images $p_*,q_*$ by generator words. Prepending a kernel pair with images $(a,b^{-1})$ gives the test
   $$
                 b^{-1}a=q_*^{-1}u p_*^{-1}\pmod{J^k},
                      \qquad a\in A^\times,\ b\in B^\times .
   $$
   Use the regular module of $M/J^k$ with right and left multiplication by the images of $A,B$. Apply [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) at the identity to the vector $1$. The two coefficient images commute. Lift the units to $A,B$ and then the physical pairs by [lift](2_tables.md#6_auxiliary/2_tables::lem::lift) and [kernels](6_projections.md#6_auxiliary/6_projections::lem::kernels). A successful identity-label lift at level $i$ allows us to write old lifts as new lifts followed by that one. The target becomes $q_*^{-1}u p_*^{-1}$ with $p_*,q_*$ now the successful images. This is $1$ modulo $J^i$. Use the same tests for generator lifts to $1$.

2. **Kernel and normalization.** The kernel images in $\Gamma$ are $(a,b^{-1})$ for $(a,b)\in\mathcal R^\times$, since each inverse lies in the finite tuple algebra. The residue map onto $C$ also surjects on units by [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). Conjugation by a lift acts on this tuple algebra by
   $$
                          (a,b)\longmapsto(p^{-1}a p,q b q^{-1}).
   $$
   This preserves the congruence since $q\equiv p^{-1}\bmod J^i$. Thus conjugation by $\bar p$ normalizes $C$. $\blacksquare$

---

<a id="6_auxiliary/15_layers::lem::quotient"></a>`lem::quotient` << [def::layer](#6_auxiliary/15_layers::def::layer)

**Lemma (A quotient with two embeddings).**

One can construct an algebra $U_i$ with two unital embeddings of $C$ and an algebra map $\pi:U_i\to C$ left inverse to both, with
$$
        \dim_F C\le\dim_F U_i\le
              \dim_F C+\dim_F(J^i/J^{i+1})\le\dim_F M .
$$
It carries a linear action $T_g$ of $\Gamma$ such that a kernel lift of first residue $c$ acts by $z\mapsto c^{-1} z c$, using the left and right embeddings respectively. For the classes $x=[1]$ and $y=[u]$ constructed below, $\pi(x)=\pi(y)=1$. The equation $x T_g=y$ is exactly the next congruence $q p\equiv u\bmod J^{i+1}$ up to a computable kernel correction with first residue one.

**Proof.**

1. **The space.** In $R=M/J^{i+1}$ put $I=J^i/J^{i+1}$, $J_*=J/J^{i+1}$ and write $A_*,B_*$ for the two images. Then $I J_*=J_* I=0$. Let $N_i$ be the preimage of the intersection of the images of $A_*,B_*$ in $R/I$. Set $A_N=A_*\cap N_i$, $B_N=B_*\cap N_i$. We have
   $$
   \begin{aligned}
        N_i&=A_N+I=B_N+I,\\
        K_i&=(A_N\cap J_*)+(B_N\cap J_*),\qquad U_i=N_i/K_i .
   \end{aligned}
   $$
   Each summand of $K_i$ is an ideal of $N_i$, using the corresponding expression for $N_i$ and annihilation on both sides. The image of $N_i$ in $W$ is $C$. It induces $\pi$ with kernel equal to the image of $I$, since all zero-residue elements in $A_N$ disappear.

   More explicitly, an element of $N_i$ agrees modulo $I$ with an element of $A_*$ and with one of $B_*$. Both elements belong to $N_i$ by construction. For $a\in A_N\cap J_*$ and $n=a'+v\in A_N+I$, the products $an$ and $na$ are $aa'$ and $a'a$ because $v\in I$. Both lie in $A_N\cap J_*$. The proof for the other summand uses $B_N+I$. This makes the quotient an algebra.

   The kernel of reduction on the image of $A_N$ in $U_i$ vanishes, as $A_N\cap J_*\subseteq K_i$. The same holds for $B_N$. Both images therefore represent $C$ faithfully. Two representatives of the same $c$ in the two images can still differ by a class coming from $I$. Equating the embeddings at this stage would discard information from the layer under examination.

   Thus both $A_N$ and $B_N$ have images mapping isomorphically to $C$. Use the copy from $B_N$ for left multiplication and that from $A_N$ for right multiplication. These actions commute by associativity. The dimension bounds follow since $\dim C\le\dim W$ and $I$ is a layer of $J$.

2. **Action.** For brackets denoting quotient classes use $x=[1]$, $y=[u]$ and
   $$
                              [z]T_g=[q z p].
   $$
   Modulo $I$ the map is conjugation by $p$, preserving the intersection. On $A_N\cap J_*$ replace $q$ by $p^{-1}$ using annihilation. On $B_N\cap J_*$ replace $p$ by $q^{-1}$. Thus the two summands of $K_i$ are preserved. Inverse lifts give equality. The product of lift pairs gives the right-action law, and
   $$
              q b z a p=(q b q^{-1})(q z p)(p^{-1}a p)
   $$
   gives the same conjugation by $\bar p$ on both coefficient actions. Also $\pi([z]T_g)=\bar p^{-1}\pi([z])\bar p$. The kernel formula follows from the two embeddings.

3. **Exact correction.** If $xT_g=y$, then $u-q p\in I\cap K_i$ in $R$. Solve linearly for a decomposition $a_0-b_0$ with $a_0\in A_N\cap J_*$ and $b_0\in B_N\cap J_*$. Lift to $A,B$. These elements have zero residue and agree modulo $J^i$, so $(1+a_0,1+b_0)$ is a unit of $\mathcal R$ of first residue one. Append its kernel pair on the right. In $R$ this changes the product to
   $$
                (1+b_0)^{-1} q p(1+a_0)
                            =q p+(a_0-b_0)=u .
   $$
   To check the equality without a truncated inverse expansion, set $\delta=q p-1$ and $\eta=a_0-b_0$. Both are in $I$. Then in $R$,

   $$
       q p(1+a_0)=1+\delta+a_0
          =(1+b_0)(1+\delta+\eta).
   $$

   The discarded products vanish because $I J_*=J_* I=0$. Multiplying on the left by $(1+b_0)^{-1}$ proves the equality. Conversely such a kernel pair acts trivially on $U_i$ by the kernel action formula with $c=1$. The same argument works for source comparisons. $\blacksquare$

---

## Refining the residual correction group

<a id="6_auxiliary/15_layers::def::current"></a>`def::current` << [def::layer](#6_auxiliary/15_layers::def::layer)

**Definition (Current source subgroup).**

Keep $\Gamma_0\le\Gamma$ projecting onto $H$ with stored generator lifts. It contains all source solutions at the new layer and all solutions there to the current target. Its kernel consists of exactly the kernel lifts of $\Gamma$ with first residue in $C_0^\times$, for a unital $C_0\le C$ normalized by the first residues of $\Gamma_0$. Start with $\Gamma_0=\Gamma$, $C_0=C$. The equivalence of [quotient](#6_auxiliary/15_layers::lem::quotient) applies within every such subgroup since all kernel lifts with first residue one remain available.

---

<a id="6_auxiliary/15_layers::lem::ideal"></a>`lem::ideal` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (An ideal giving a strict subalgebra).**

Let $W=M/\operatorname{rad}M$ and let $C_0\le W$ be unital with nonzero radical. Put $D=W\operatorname{rad} C_0$. Then
$$
                           L=\{z\in M:D\bar z\subseteq D\}
$$
is a proper unital subalgebra. All units of $M$ whose residues normalize $C_0$ belong to $L^\times$.

**Proof.**

The nonzero left ideal $D$ cannot be two-sided. Otherwise in the product of simple matrix blocks of $W$ it is a sum of full factors. Let $e$ be its central identity and write $N=\operatorname{rad} C_0$. We have $eN=N$ since $N\subseteq D$. It follows that $D N$ contains $N$, and it is itself a left ideal of $W$, so it contains $W N=D$. The reverse inclusion follows from $N\subseteq D$ because $D$ is a left ideal. Iterating $D N=D$ contradicts nilpotence of $N$.

Thus some right multiplication fails to preserve $D$. Every normalizing residue $t$ carries the radical onto itself by conjugation, so $D t=W t(t^{-1}N t)=W N=D$. Its inverse has the same property. Taking inverse images proves both assertions. $\blacksquare$

---

<a id="6_auxiliary/15_layers::lem::realize"></a>`lem::realize` << [def::current](#6_auxiliary/15_layers::def::current)

**Lemma (One matrix system for the layer).**

Suppose $C$ and $C_0$ are semisimple. There is a polynomial-size matrix algebra with a faithful representation $c\mapsto R_c$ of $C$, a linear injection $\lambda:U_i\to\operatorname{End}_F(P\oplus Q)$ and a representation $\mathcal S$ of $\Gamma$ such that
$$
   R_b\lambda(z)R_a=\lambda(b z a),\qquad
   \mathcal S_g^{-1}\lambda(z)\mathcal S_g=\lambda(zT_g).
$$
For a chosen lift $g\in\Gamma_0$ over $h$ put $S_h=\mathcal S_g$, taking $S_1=1$. The layer comparison is equivalent to
$$
                    \lambda(x)R_a S_h=R_b S_h\lambda(y),
                                  \qquad a,b\in C_0^\times .
$$
It forces $a=b$. With the group hypothesis of [component](14_components.md#6_auxiliary/14_components::def::component) the comparison therefore uses that theorem with charged dimension exactly $\dim_F U_i$.

**Proof.**

1. **A faithful linear realization.** Use $P=W$ as a right $C$-module, and $Q=W\otimes_C U_i$, balanced with the left embedding of [quotient](#6_auxiliary/15_layers::lem::quotient) and carrying the right action from the other embedding. Let $R_c$ act on both summands by right multiplication. It is faithful on the first. Define $\lambda(z)$ by $l\mapsto l\otimes z$ from $P$ to $Q$, zero on $Q$.

   The inclusion $C\subseteq W$ has a right $C$-linear retraction by semisimplicity. Explicitly split by the simple central idempotents and use matrix units to identify the diagonal copies. A submodule uses the same subspace in each copy, so completing a basis on one copy gives a module complement. Tensor the retraction with the identity to see $1\otimes z$ map to $z$ in $C\otimes_C U_i$. This proves injectivity. Balancing gives the coefficient identity.

   In the first formula of the lemma the order can be checked on $l\in W$. The successive values are $lb$, then $lb\otimes z=l\otimes b z$, and finally $l\otimes b z a$. The first equality in the tensor product uses the left copy of $C$, while the last operation uses the right copy. Both sides vanish on $Q$.

2. **Representing the lifts.** For $g$ of images $p,q$ act by
   $$
       l\longmapsto l\bar p,\qquad
       l\otimes z\longmapsto l\bar p\otimes(zT_g).
   $$
   Balancing is respected since $(l c)\bar p=(l\bar p)(\bar p^{-1}c\bar p)$, the same conjugation that acts on the left coefficients of $U_i$. The pair law gives a representation. In addition to the asserted conjugation of $\lambda$ we obtain
   $$
                         \mathcal S_g^{-1}R_c\mathcal S_g
                                 =R_{\bar p^{-1}c\bar p}.
   $$
   A kernel lift with first residue $c$ acts on $Q$ by
   $$
                    l c\otimes(c^{-1} z c)=l\otimes z c .
   $$
   Hence it acts as $R_c$ on both summands. The allowed system at $h$ is precisely $R_{C_0^\times}S_h$. It normalizes $R_{C_0}$ and has defects in its unit group.

3. **One common unit.** By injectivity the matrix comparison says $(b^{-1}x a)T_g=y$. Applying $\pi$ gives $\bar p^{-1} b^{-1}a\bar p=1$, so $a=b$. Conversely a common $a$ is realized by a kernel lift through $\mathcal R$ by [align](#6_auxiliary/15_layers::lem::align) and this lift belongs to $\Gamma_0$. We can therefore recover exactly the layer test of [quotient](#6_auxiliary/15_layers::lem::quotient). The same holds with target $x$.

   Conversely, if a label lifts to an actual solution of the congruence, its lift in $\Gamma_0$ is a kernel element times the chosen generator-word lift over that label. The kernel element acts on both summands by the same $R_a$. Thus the matrices in the displayed comparison capture that solution. In the other direction, after a matrix pass, the correction of first residue one from [quotient](#6_auxiliary/15_layers::lem::quotient) completes the congruence within $\Gamma_0$.

   The space $\lambda(U_i)$ is stable under both coefficients and the system conjugations. Its dimension is at least $\dim C\ge\dim C_0$. In particular [component](14_components.md#6_auxiliary/14_components::thm::component) charges this subspace alone. Forming the balanced tensor by quotienting by the span of its defining relations and computing its operators uses polynomial-size local data. $\blacksquare$

---

<a id="6_auxiliary/15_layers::thm::layer"></a>`thm::layer` << [def::current](#6_auxiliary/15_layers::def::current), [6_auxiliary/14_components::def::requests](14_components.md#6_auxiliary/14_components::def::requests)

**Theorem (Direct layer lifting).**

Assume the group hypothesis of [component](14_components.md#6_auxiliary/14_components::def::component). At a layer with full success modulo $J^i$, one can establish full success modulo $J^{i+1}$, return a strict common history, or return a non-full permutation restriction. Only the last case can use a family of [requests](14_components.md#6_auxiliary/14_components::def::requests), with budget $\dim_F U_i\le\dim_F M$. Outside the component comparisons and the handling of a returned history the work takes polynomial time.

**Proof.**

1. **A strict history or a comparison.** Align by [align](#6_auxiliary/15_layers::lem::align) and start as in [current](#6_auxiliary/15_layers::def::current). If $\operatorname{rad} C_0\ne0$, take $L$ of [ideal](#6_auxiliary/15_layers::lem::ideal). Both $p,q$ of every current lift belong to $L^\times$ because their residues are inverse and normalize $C_0$. Return this necessary condition. Otherwise apply [realize](#6_auxiliary/15_layers::lem::realize). The initial $C$ is semisimple on this branch since the radical case would already have terminated. Invoke [component](14_components.md#6_auxiliary/14_components::thm::component). A permutation restriction gives the same result at the new layer by the exact correction of [quotient](#6_auxiliary/15_layers::lem::quotient). Full success permits the next layer.

2. **A side restriction.** Let $G_1$ be the supplied subgroup of pairs in the matrix system, with kernel $R_{C_1^\times}$ for $C_1<C_0$, and target coset $G_1(1,R_{c_*})$. The two allowed systems are identical and every solution has the same matrix on the two sides. A restriction on either side therefore applies to this one matrix.

   Take the inverse image $\Gamma_1$ in $\Gamma_0$ under $g\mapsto(h,\mathcal S_g)$. It projects onto $H$ and its kernel consists exactly of the old kernel lifts with first residue in $C_1^\times$ by faithfulness. The first residues normalize $C_1$ by the conjugation formula.

   For the supplied generator lifts and the target representative remove the stored lift of the same label on the right. Read the residual coefficient by evaluating on $1\in W$ and lift through $\mathcal R$. In particular let $g_*$ over identity represent $R_{c_*}$ with images $p_*,q_*$. Replace $u$ by $q_*^{-1}u p_*^{-1}$.

   It is still one modulo $J^i$ and its class is $y T_{g_*^{-1}}$. Every preceding source solution belongs to $\Gamma_1$ and every target solution belongs to $\Gamma_1 g_*$. Composing with the inverse of $g_*$ therefore restores [current](#6_auxiliary/15_layers::def::current), and appending it recovers the previous target. The first-residue-one correction remains available. Iterate with $C_1$. This lowers algebra dimension strictly even if the unit groups coincide.

   In detail the lift of a source solution maps to the common matrix of a source comparison, so it lies in the inverse image of $G_1$. A target solution maps to the target coset and becomes an element of that inverse image after multiplication on the right by $g_*^{-1}$. The new image product is $q_*^{-1}q p p_*^{-1}$. This gives the stated target update and proves preservation of solutions in both directions.

3. **Returning to the original coordinates.** Store in order the product of all identity-label changes taking current solutions back to the original ones. If its images are $v,w$, the original images are $p v,w q$. A strict history thus gives the conditions
   $$
                p_{\rm old}\in L^\times v,\qquad
                q_{\rm old}\in w L^\times
   $$
   of [cut](6_projections.md#6_auxiliary/6_projections::lem::cut). On full success the specified tests permit realignment for the next layer in the original permitted system and recovery of its entire source kernel and generator lifts. Each layer has at most $\dim C$ strict subgroup updates, with actual matrices and freshly computed bases. This proves the bounds. $\blacksquare$
