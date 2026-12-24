---
namespace: 3_algebra/6_unitary
imports:
  - 3_models.md
  - 5_linear.md
---

# Restricting unitary and symplectic modules

The useful part of a parabolic subgroup is a group of order prime to the coefficient characteristic. Its central characters expose a matrix algebra even when the ambient module has a nonsplit restriction to the smaller classical group. We use the idea of the parabolic arguments in [GLT](../references.md#references::ref::GLT) and give the module maps explicitly.

<a id="3_algebra/6_unitary::def::parabolic"></a>`def::parabolic` << [3_algebra/5_linear::def::dual](5_linear.md#3_algebra/5_linear::def::dual)

**Definition (One restriction).**
Use [dual](5_linear.md#3_algebra/5_linear::def::dual) in the unitary or symplectic series. For the matrix formulas and equivariant maps here and in the next module, write left actions on columns, replacing a right action by $g\cdot x=x\rho(g^{-1})$. After transposing rows the matrix on columns is $\rho(g^{-1})^{\mathsf T}$. This convention preserves equivariance, stabilizers and invariant spaces. On the natural space the invariant form identifies the dual action with the usual column action as a permutation action, semilinearly in the unitary case.

Write $G_j$ for the same series in natural dimension $j$ over the same field. For $j\ge20$ remove $a/2$ hyperbolic pairs, leaving the perpendicular complement $B$ of dimension $j-a$. Let $G_{j-a}$ act on $B$ and fix the removed pairs pointwise. We use the following numbers of vectors $b$ in a parameter $z\in B^b$.

| Series | $a$ | $b$ | $\lvert B\rvert^{b/2}$ |
| --- | ---: | ---: | ---: |
| Special unitary | 2 | 1 | $q^{j-2}$ |
| Symplectic, $q$ even | 4 | 2 | $q^{j-4}$ |
| Symplectic, $q$ odd | 2 | 1 | $q^{(j-2)/2}$ |

Use the hyperbolic models of [hyperbolic](3_models.md#3_algebra/3_models::lem::hyperbolic). Brackets denote the alternating form with $[e_i,f_k]=\delta_{ik}$. A Hermitian form $(x,y)$ is linear in $y$, with $\bar z=z^q$ on scalars. Choose $\kappa+\bar\kappa=1$ in the unitary case. Trace onto $\mathbb F_q$ is surjective since the nonzero polynomial $z+z^q$ has degree less than $q^2$ and is $\mathbb F_q$-linear. Norm onto the nonzero scalars is surjective by cyclicity.

---

<a id="3_algebra/6_unitary::lem::parameters"></a>`lem::parameters` << [def::parabolic](#3_algebra/6_unitary::def::parabolic)

**Lemma (The central parameter).**
Inside $G_j$ there are central parameters $Z(t)$ of a subgroup $N$ and representatives $U(z)$ for its quotient by $Z$, where $z\in B^b$. The subgroup $G_{j-a}$ centralizes $Z$ and sends $U(z)$ to $U(gz)$ by conjugation. The multiplication is
$$
              U(z)U(w)=Z(c(z,w))U(z+w)
$$
with $c$ biadditive and additive over orthogonal direct sums of the space. For each $z\ne0$ the values $c(z,w)-c(w,z)$ cover a specified nonzero subgroup $Z_0$ of the parameter group, whose nonidentity elements give nonscalar matrices.

**Proof.**

1. **Special unitary.** Fix $e$ of a removed pair $e,f$ with $(e,f)=1$. Send
   $$
        x\mapsto x-(z,x)e\quad(x\in B),\qquad
        f\mapsto f+z+t e,\qquad t+\bar t=-(z,z).
   $$
   The mixed pairings with the image of $f$ vanish, the trace condition gives its zero norm and the matrices are unitriangular. The product adds the two $z$'s and adds the $t$'s with correction $-(z,w)$. At $z=0$ this gives the central trace-zero line $Z=Z_0$. Take $U(z)$ at $t=-\kappa(z,z)$. Then
   $$
       c(z,w)=\kappa(w,z)-\bar\kappa(z,w),\qquad
       c(z,w)-c(w,z)=(w,z)-(z,w).
   $$
   For nonzero $z$, $(z,w)$ ranges over $\mathbb F_{q^2}$ and $\bar y-y$ ranges over the trace-zero line.

2. **Even symplectic.** Fix $e_1,e_2$ and for a two by two matrix $R$ send
   $$
   \begin{aligned}
      x&\mapsto x+\sum_i[z_i,x]e_i\quad(x\in B),\\
      f_k&\mapsto f_k+z_k+\sum_iR_{ik}e_i,\qquad
          R+R^{\mathsf T}=([z_i,z_k])_{ik}.
   \end{aligned}
   $$
   The displayed matrix condition gives the zero pairings between the images of the $f_k$. Other pairings follow by cancellation. Products add the parameters with extra matrix $([z_i,w_k])_{ik}$. The central group at $z=0$ is the space of symmetric matrices. Choose the section with only $R_{12}=[z_1,z_2]$ possibly nonzero. Subtracting the section at $z+w$ gives
   $$
           c(z,w)=\begin{pmatrix}
                [z_1,w_1]&[z_2,w_1]\\
                [z_2,w_1]&[z_2,w_2]
                      \end{pmatrix}.
   $$
   The commutator parameter has zero diagonal and off-diagonal entry $[z_2,w_1]+[w_2,z_1]$. For nonzero $z$ it covers the off-diagonal symmetric line $Z_0$.

3. **Odd symplectic.** Use one pair. Fix $e$, send $x\mapsto x+[z,x]e$ on $B$ and $f\mapsto f+z+te$, with $t\in\mathbb F_q$. The pairing with $f$ is preserved since $[x,z]+[z,x]=0$. The product adds parameters with correction $[z,w]$. Use $Z=Z_0=\mathbb F_q$ at $z=0$ and $t=0$ in the section. Then $c(z,w)=[z,w]$ and $2[z,w]$ ranges over the field.

In each case a nonzero central parameter changes some $f_i$ and fixes the $e_i$, so is nonscalar. The formulas show the claimed conjugations, biadditivity and orthogonal additivity. $\blacksquare$

---

## The matrix algebra on a character space

<a id="3_algebra/6_unitary::def::twisted"></a>`def::twisted` << [def::parabolic](#3_algebra/6_unitary::def::parabolic)

**Definition (Twisted multiplication).**
Fix a character $\chi:Z\to K^\times$ nontrivial on $Z_0$ from [parameters](#3_algebra/6_unitary::lem::parameters). For any nondegenerate space $C$ of the same series use the formula for $c$ there, keeping $\kappa$ fixed if needed. On a $K$-basis indexed by $C^b$ use the product
$$
                 D_zD_w=\chi(c(z,w))D_{z+w}.
$$
Biadditivity gives associativity, $D_0$ is the identity and each $D_z$ is a unit. Write $\mathcal D(C,\chi)$ for this algebra.

---

<a id="3_algebra/6_unitary::lem::matrix"></a>`lem::matrix` << [def::twisted](#3_algebra/6_unitary::def::twisted)

**Lemma (The implementing module).**
The algebra $\mathcal D(C,\chi)$ is the full endomorphism algebra of a space $W(C,\chi)$ of dimension $|C|^{b/2}$. If $\dim C\ge16$, its classical group has a genuine action on this space implementing $D_z\mapsto D_{gz}$. On restriction to the group of a nondegenerate summand $C'$ of dimension at least sixteen, fixing the other summand, $W(C,\chi)$ contains a copy of $W(C',\chi)$.

**Proof.**

1. **Simplicity.** Conjugation by $D_w$ multiplies $D_z$ by $\chi(c(w,z)-c(z,w))$. These characters of $w$ are distinct by [parameters](#3_algebra/6_unitary::lem::parameters) applied to each nonzero difference of indices. Averaging these conjugations against the inverse of one character projects onto its basis line. The denominator $|C|^b$ is invertible in $K$, and the sum of a nontrivial character vanishes by translation. Thus every nonzero two-sided ideal contains a basis unit. The algebra is simple. Over $K$ it is a full matrix algebra by Artin–Wedderburn, and comparing dimensions gives the assertion.

2. **Action and restriction.** The isometry group in the given series acts by automorphisms of this algebra. Each is implemented by an invertible matrix unique up to scalar, by transport of matrix units. This gives a projective action which lifts uniquely by [linearize](5_linear.md#3_algebra/5_linear::lem::linearize). On $C=C'\perp C''$ the product basis identifies the algebra with $\mathcal D(C',\chi)\otimes\mathcal D(C'',\chi)$.

   Its simple module identifies with the tensor product of the simple modules. On the smaller group the first genuine action tensored with the identity implements the same conjugation as the restricted action. The scalar discrepancy is a character of the smaller perfect group and vanishes. Tensor with any nonzero vector of the second factor. This does not require a group lift on the smaller complement $C''$. $\blacksquare$

---

<a id="3_algebra/6_unitary::lem::descent"></a>`lem::descent` << [def::parabolic](#3_algebra/6_unitary::def::parabolic), [def::twisted](#3_algebra/6_unitary::def::twisted)

**Lemma (A genuine quotient on the complement).**
For a nontrivial simple $K G_j$-module $Y$ with $j\ge20$ there are a character as in [twisted](#3_algebra/6_unitary::def::twisted) and a simple $K G_{j-a}$-module $Y'$ with an equivariant surjection
$$
       Y\!\downarrow_{G_{j-a}}\ \longrightarrow\
            W(B,\chi)\otimes Y',\qquad
       \dim Y\ge |B|^{b/2}\dim Y' .
$$

**Proof.**
If $Z_0$ acts trivially, the kernel has nontrivial image in the simple scalar quotient by [parameters](#3_algebra/6_unitary::lem::parameters). Its image is then the whole quotient. The remaining action would be abelian, hence trivial by perfection. Thus some character $\chi$ nontrivial on $Z_0$ occurs. Since $Z$ is an $\ell$-group and $p\ne\ell$, projection to its $\chi$-space $Y_\chi$ exists and commutes with $G_{j-a}$.

On $Y_\chi$ the operators $U(z)$ make it a unital module of $\mathcal D(B,\chi)$. By [matrix](#3_algebra/6_unitary::lem::matrix) and the matrix units this is $W(B,\chi)\otimes L$ for a nonzero multiplicity space $L$. After dividing each complementary action matrix by the implementing matrix on the first factor we get an element of the commutant $1\otimes\operatorname{End}(L)$.

This gives a genuine action on $L$, since both original actions are genuine and the two tensor factors commute. Choose a simple quotient of $L$. Compose the projection onto $Y_\chi$ with the quotient on the second factor. The map is onto even if the complementary restriction is not semisimple. $\blacksquare$
