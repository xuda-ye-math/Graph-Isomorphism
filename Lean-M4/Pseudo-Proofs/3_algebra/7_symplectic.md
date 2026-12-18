---
namespace: 3_algebra/7_symplectic
imports:
  - 5_linear.md
  - 6_unitary.md
---

# Permutation modules for the second and fourth powers

A complement quotient supplies a map on a subgroup, whereas the coordinates must transport under the whole group. We first turn the implementing modules into permutation modules by a bounded tensor power. We then use all translates of one nonzero subgroup map to obtain an injection.

<a id="3_algebra/7_symplectic::lem::powers"></a>`lem::powers` << [3_algebra/6_unitary::def::twisted](6_unitary.md#3_algebra/6_unitary::def::twisted), [3_algebra/6_unitary::def::parabolic](6_unitary.md#3_algebra/6_unitary::def::parabolic)

**Lemma (Genuine permutation actions).**
With $C,\chi,W=W(C,\chi)$ as in [matrix](6_unitary.md#3_algebra/6_unitary::lem::matrix) and $\dim C\ge16$, there are genuine module isomorphisms
$$
    W^{\otimes e}\simeq K[C^{be/2}],\qquad
    e=\begin{cases}
          2&\text{in unitary type or even-field symplectic type},\\
          4&\text{in odd-field symplectic type}.
       \end{cases}
$$

**Proof.**

1. **The dual.** The operators $D_z^{-\mathsf T}$ on $W^*$ have the same product as the $D_z$ with character $\chi^{-1}$, since inverse transpose preserves order of multiplication. They are a basis because each is proportional to $D_{-z}^{\mathsf T}$. Both bases are permuted under the respective conjugation actions.

   In particular $W\otimes W^*\simeq\operatorname{End}(W)\simeq K[C^b]$. An equivariant isomorphism between full endomorphism algebras of two genuine modules for this group gives an isomorphism of the modules. Indeed transport of matrix units gives a linear isomorphism, and any scalar discrepancy in the group actions is a character, trivial by perfection.

2. **Two copies.** In even-field symplectic type $\chi=\chi^{-1}$. In unitary type choose $\delta$ of norm $-1$. Then $c(\delta z,\delta w)=-c(z,w)$, and scaling commutes with the group. Thus $D_z\mapsto D_{\delta z}^{-\mathsf T}$ is an equivariant isomorphism of the two matrix algebras, with $\delta=1$ in the even symplectic case. Hence $W\simeq W^*$, proving the assertion.

3. **Four copies.** For odd $q$ choose $v,w\in\mathbb F_q$ with $v^2+w^2=-1$. Squares and $-1$ minus squares each have $(q+1)/2$ members and intersect. On slots two and four of $C^4$ apply the matrix with columns $(v,w)^{\mathsf T},(-w,v)^{\mathsf T}$. Keep the first and third slots unchanged. This is invertible and commutes with the diagonal group. Calling it $R$, we have
   $$
       \sum_{i=1}^4[(Rz)_i,(Rz')_i]
                    =\sum_{i=1}^4(-1)^{i+1}[z_i,z'_i] .
   $$
   Therefore the tensor of the four $D_{(Rz)_i}$ has exactly the multiplication rule, as $z$ varies, of
   $$
           D_{z_1}\otimes D_{z_2}^{-\mathsf T}\otimes
           D_{z_3}\otimes D_{z_4}^{-\mathsf T}.
   $$
   These are two bases, giving an equivariant algebra isomorphism. Part 1 identifies $W^{\otimes4}$ with $(W\otimes W^*)^{\otimes2}\simeq K[C^2]$. The change of indices takes place over the defining field, so also works for $p=2$. $\blacksquare$

---

<a id="3_algebra/7_symplectic::lem::embed"></a>`lem::embed` << [3_algebra/5_linear::def::dual](5_linear.md#3_algebra/5_linear::def::dual), [3_algebra/6_unitary::def::parabolic](6_unitary.md#3_algebra/6_unitary::def::parabolic), [3_algebra/6_unitary::def::twisted](6_unitary.md#3_algebra/6_unitary::def::twisted)

**Lemma (Embedding the irreducible module).**
There are $t\ge1$ characters $\chi_1,\ldots,\chi_t$ as in [twisted](6_unitary.md#3_algebra/6_unitary::def::twisted) and a pointwise stabilizer $H$ of $f\le23t$ ordered natural vectors such that
$$
      X_K\ \hookrightarrow\ K[G/H]\otimes
                \bigotimes_{i=1}^t W(A,\chi_i),
      \qquad
      \log_q h\ge st/4 .
$$

**Proof.**

1. **Dimension drop.** Begin with the simple $K G_s$-module $X_K$ obtained by [linearize](5_linear.md#3_algebra/5_linear::lem::linearize). Apply [descent](6_unitary.md#3_algebra/6_unitary::lem::descent) while the current simple module is nontrivial and the natural dimension is at least twenty. If there are $t$ steps, the final dimension $r=s-at$ is at least sixteen. Tensor each new surjection with the restrictions of the preceding implementing modules. Composition gives a $G_r$-surjection from $X_K$ onto their restricted product tensored with the last simple module. The three dimensions in [parabolic](6_unitary.md#3_algebra/6_unitary::def::parabolic) give
   $$
       \log_q h\ \ge\ \frac12\sum_{i=1}^t(s-ai)
            =\frac{t(s+r-a)}4\ge\frac{st}4 .
   $$

2. **A subgroup map.** Put $D=\bigotimes_i W(A,\chi_i)$. If the terminal simple module is trivial, put $H=G_r$ and take the $f=at$ vectors in the removed hyperbolic pairs. Their pointwise stabilizer is exactly $H$ because their span is nondegenerate, and in unitary type the remaining block must have determinant one. Embed each earlier implementing module into the corresponding full-dimensional module on restriction by [matrix](6_unitary.md#3_algebra/6_unitary::lem::matrix). Composing with part 1 gives a nonzero $H$-map $\varphi:X_K\to D$.

   If the terminal simple module is nontrivial, then $r\le19$. Take $H=1$ and a full basis of $f=s=at+r\le23t$ vectors. Any nonzero linear map $\varphi:X_K\to D$ suffices.

3. **Inducing the map.** In the left-action notation the required map is
   $$
              x\longmapsto
                 \sum_{gH\in G/H} e_{gH}\otimes g\varphi(g^{-1}x).
   $$
   Replacing $g$ by $gu$ with $u\in H$ leaves the term unchanged by $H$-equivariance. Translating the summands proves equivariance for $G$. The identity coset shows nonvanishing. Its kernel is zero by simplicity of $X_K$. This proves the embedding without splitting the surjection of part 1. $\blacksquare$

---

<a id="3_algebra/7_symplectic::thm::families"></a>`thm::families` << [3_algebra/5_linear::def::dual](5_linear.md#3_algebra/5_linear::def::dual), [3_algebra/6_unitary::def::parabolic](6_unitary.md#3_algebra/6_unitary::def::parabolic)

**Theorem (Unitary and symplectic coordinates).**
A family of degree two exists in special unitary type for all $q$ and in symplectic type for even $q$. A family of degree four exists in symplectic type for odd $q$. These families have the deterministic construction and size required by [dual](5_linear.md#3_algebra/5_linear::def::dual).

**Proof.**
Raise the embedding in [embed](#3_algebra/7_symplectic::lem::embed) to the power $e$ in [powers](#3_algebra/7_symplectic::lem::powers) and regroup factors. The target becomes the permutation module on
$$
                (G/H)^e\times A^{bet/2}.
$$
The coset $gH$ is identified with the ordered translate of the $f$ vectors. Thus this set is an invariant subset of $A^u$ with $u=ef+bet/2\le96t$. Its permutation module embeds by its point basis. Since $Q\le q^2$,
$$
                 |A|^u\le q^{192st}\le h^{768}.
$$
Apply [rational](5_linear.md#3_algebra/5_linear::lem::rational). In particular all computations of the final family are over the original field. The auxiliary characters, the subgroup map and the algebraic closure are needed only to prove termination of the fixed-space search. $\blacksquare$
