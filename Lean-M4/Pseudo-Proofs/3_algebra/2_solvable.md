---
namespace: 3_algebra/2_solvable
imports:
  - ../2_groups/1_presentations.md
  - 1_fields.md
---

# Scalar preimages and solvable transport

Two operations will end different recursions. An equation on a line reduces to a scalar preimage. The final subspace test after the support restrictions uses an explicit solvable group.

## The permutation cover and the field

<a id="3_algebra/2_solvable::def::solvable_data"></a>`def::solvable_data` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [3_algebra/1_fields::def::field_data](1_fields.md#3_algebra/1_fields::def::field_data)

**Definition (Transport on a permutation cover).**
Use a permutation group $G\le S_s$ given by generators, with an explicit action over a field of characteristic $p$ and degree $e$. In [presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation) and [field_data](1_fields.md#3_algebra/1_fields::def::field_data) charge $p$ by value. When an action is given on a quotient, its lifts act through the quotient. For a linear action write $\bar g$ for the matrix of $g$.

The subspace problem asks for the coset of all $g$ carrying a specified subspace onto another. An affine action has the form $v^g=v\bar g+f(g)$ with $f(gh)=f(g)\bar h+f(h)$. The vector problem asks for the analogous transporter of a vector.

---

<a id="3_algebra/2_solvable::lem::scalar_preimage"></a>`lem::scalar_preimage` << [def::solvable_data](#3_algebra/2_solvable::def::solvable_data)

**Lemma (Small primes in scalar and additive images).**
For a homomorphism on $G$ given by generator images, one can find the complete preimage of an element of the additive group of a prime-field space or of the multiplicative group of a given finite field. The cost is polynomial in the charged input length. Solvability of $G$ is unnecessary.

**Proof.**
1. **Additive case.** For the additive calculation one may impose the coordinates successively. Each image has order at most the characteristic, so compute the kernel and a preimage by orbit search on this additive coordinate using [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) and translate the target after each choice.

2. **Multiplicative case.** In the multiplicative calculation write $\chi$ for the homomorphism. The prime divisors of $|G|$ are at most $s$, so trial division gives its factorization. Find the order of each generator image by successively removing prime divisors from this order bound whenever the resulting power is one. For every prime contributing to the image take an element attaining the largest prime power in these orders, then raise it to the complementary part of its order in the image. Multiplying these lifts gives $a\in G$ such that $\chi(a)$ generates the image, by cyclicity of the multiplicative group. Let $t$ be this image order.

   A nonzero target lies in the image exactly when its $t$-th power is one. Find its exponent and those of all generator images relative to $\chi(a)$ by separating prime powers and using the successive digit calculation in [norm_preimage](1_fields.md#3_algebra/1_fields::lem::norm_preimage). Each trial digit has at most $s$ possibilities. If the generator $g$ has exponent $j_g$, the kernel is the normal closure<sup>[maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps)</sup> in $G$ of

   $$
                      a^t,\qquad g a^{-j_g}\quad(g\text{ a generator}).
   $$

   Indeed these elements lie in the kernel and the quotient by their normal closure is cyclic of order at most $t$. The required coset follows by the target exponent. This also works for $t=1$ with all exponents zero. $\blacksquare$

---

## The scalar on a line

<a id="3_algebra/2_solvable::lem::line"></a>`lem::line` << [def::solvable_data](#3_algebra/2_solvable::def::solvable_data)

**Lemma (Recovering a vector from a line condition).**
Let $D$ be a genuine linear action on a permutation cover, and let $x,y$ be nonzero. Suppose every element of a coset $Lr$ carries the line of $x$ to that of $y$. One can retain precisely the maps in this coset taking $x$ to $y$ in polynomial time.

**Proof.**

Both $kr$ and $r$ carry the first line to the second when $k\in L$. Thus $L$ preserves the first line. Compute $\lambda$ and the values of $\chi$ on generators from
$$
                  yD_r^{-1}=\lambda x,\qquad xD_k=\chi(k)x .
$$
The action law gives $\chi(kl)=\chi(k)\chi(l)$. Consequently $xD_{kr}=y$ exactly when $\chi(k)=\lambda$. Compute this fiber by [scalar_preimage](#3_algebra/2_solvable::lem::scalar_preimage) and restore $r$ on the right. If the action descends through a denominator, its elements in $L$ have multiplier one. This procedure also works for a proper subcoset of the line transporter. A projective choice of lifts alone would not give the homomorphism $\chi$. $\blacksquare$

---

## A polynomial terminal test

<a id="3_algebra/2_solvable::thm::solvable_cost"></a>`thm::solvable_cost` << [def::solvable_data](#3_algebra/2_solvable::def::solvable_data), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Theorem (Transport in a solvable permutation group).**
If $G$ is solvable, its linear subspace transporters and affine vector transporters can be computed deterministically, with all solutions represented by a coset, in $U^{O(1)}$ bit operations.

**Proof.**
1. **Linear actions.** First restrict the entire problem to the prime field. If $a_1,\ldots,a_e$ is a prime-field basis of the coefficient field and $w_1,\ldots,w_b$ is a basis of a specified subspace, use the $eb$ vectors $a_iw_j$ for that subspace. Replace each matrix by its prime-field matrix on the expanded basis. The underlying vector sets and their images are unchanged, so the transporter is exactly the same. This is done before any decomposition into simple modules. The dimension increases by a factor $e$.

   Apply the vector or subspace transport algorithm of [LM](../references.md#references::ref::LM) to the explicit permutation group $G$. As $G$ is solvable, every composition factor is cyclic of prime order. Thus $G\in\Gamma_2$ by [composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), irrespective of the primes dividing its order. The algorithm requires a fixed class parameter, and here it is always two. The computation is deterministic with the characteristic $p$ charged by value. The answer includes a representative and generators of the source stabilizer when nonempty.

   This argument requires solvability of the supplied permutation group. If only the matrix image or a quotient of the cover were known to be solvable, this invocation on the cover would need a separate justification.

2. **Affine actions.** For an affine action use the genuine linear action $(v,z)^g=(v\bar g+zf(g),z)$ and compare the vectors with last coordinate one. The displayed formula composes by the cocycle law. All calls here use an explicit solvable permutation group. $\blacksquare$
