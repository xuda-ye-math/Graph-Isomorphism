---
namespace: 3_algebra/5_linear
imports:
  - 1_fields.md
  - 3_models.md
---

# Rational dual coordinates and the special linear case

For a projective representation, a functional up to a scalar has a well-defined image. Its kernel is therefore a possible label even when a consistent linear lift on the full automorphism group is unavailable. We will construct enough labels to separate vectors. A small index by itself suffices for a single irreducible module. A tensor power needs a spanning argument as well.

<a id="3_algebra/5_linear::def::dual"></a>`def::dual` << [3_algebra/3_models::def::classical](3_models.md#3_algebra/3_models::def::classical), [3_algebra/1_fields::def::field_data](1_fields.md#3_algebra/1_fields::def::field_data)

**Definition (Cross-characteristic data).**
Use a model of [classical](3_models.md#3_algebra/3_models::def::classical) with natural dimension $s\ge20$, field parameter $q$ and defining prime $\ell$. Write $A$ for the natural space, $G=\widetilde T$ and $T$ for its simple scalar quotient. The matrix field has order $Q\in\{q,q^2\}$. Let
$$
                 T=\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T).
$$
Supply the groups by explicit lists with the identifications. Give a projective action of $J$ by matrix lifts evaluable in polynomial time on the listed elements on a space $X$ of dimension $h\ge2$ over an explicit finite field $E$ of characteristic $p\ne\ell$. Its restriction to $T$ is projectively faithful and absolutely irreducible. Put $K=\overline E$ and $X_K=K\otimes_E X$.

For the right action use the dual arrow $\varphi\mapsto(x\mapsto\varphi(xg^{-1}))$. A family of degree $a$ is a $J$-invariant list of $E$-lines spanning $(X^*)^{\otimes a}$, with representatives over $E$. Require size $(h+2)^{O(1)}$ and deterministic construction in time polynomial in the explicit lists and [field_data](1_fields.md#3_algebra/1_fields::def::field_data). Constants are absolute. Ranks with $16\le s<20$ may always be priced by the bounded-rank argument of [families](3_models.md#3_algebra/3_models::lem::families).

---

<a id="3_algebra/5_linear::lem::linearize"></a>`lem::linearize` << [def::dual](#3_algebra/5_linear::def::dual)

**Lemma (Covers and rational lifts).**
For the special linear, special unitary and symplectic models in natural dimension at least sixteen, the inner projective action pulls back to a constructible linear action of $G$ over $E$. Every projective action of such a $G$ over $K$ also lifts uniquely. In all four series $[J:T]\le 3\log |T|$.

**Proof.**
By [Nguyen](../references.md#references::ref::Nguyen) the Schur cover of the simple group is isomorphic to the indicated simply connected group in this range. In particular the latter is perfect. The universal central extension maps onto this particular cover, since its image times the central kernel fills the group and the group is perfect. Equality of orders makes the map an isomorphism. Thus the extension applies to the specified quotient map.

Pull back $\operatorname{GL}(X)\to\operatorname{PGL}(X)$ to $T$. This is a central extension over $E$ itself. The universal property gives the lift on $G$. To evaluate it, form the commutators of arbitrary representative matrices for every pair of elements of $G$. Scalar choices cancel, giving the genuine values on all commutators. They generate $G$, so table traversal gives its entire linear action without searching through $E^\times$.

For a projective action of $G$ itself, pull back to an extension $D\to G$. Its derived subgroup $D'$ maps onto $G$. A lift of a central element of $G$ has central commutators with $D$, so its commutator map is a homomorphism to the central kernel. Hence it centralizes $D'$. Thus $D'\to T$ is central. The universal map $G\to D'$ projects to the identity on $G$ by uniqueness over $T$. This gives the lift. Two lifts differ by a character of the perfect group and agree. The finitely many representative matrices over $K$ may first be placed in a finite extension of $E$.

The index estimate follows from [BEJ](../references.md#references::ref::BEJ) and $\mu(T)\le |T|$. The orthogonal case will not need a lift to $G$. $\blacksquare$

---

<a id="3_algebra/5_linear::lem::rational"></a>`lem::rational` << [def::dual](#3_algebra/5_linear::def::dual)

**Lemma (From a permutation module to rational lines).**
Suppose the lift of [linearize](#3_algebra/5_linear::lem::linearize) exists. If there is a $G$-equivariant embedding
$$
             X_K^{\otimes a}\ \longrightarrow\ K[A^u]
       \qquad\text{with}\qquad |A|^u\le(h+2)^C
$$
for a fixed $a\ge1$ and an absolute $C$, one can construct a family of degree $a$.

**Proof.**

1. **Taking duals.** Write $Z=(X^*)^{\otimes a}$. The point basis identifies the permutation module with its dual, so dualizing gives a surjection $K[A^u]\to K\otimes_E Z$. The image of each point is fixed by its stabilizer. Consequently the sum of the fixed spaces of all the point stabilizers is the whole target. A fixed space is the kernel of the stacked differences from the identity. Extension to $K$ preserves the ranks of these equations and of the sum of the resulting spaces. Thus
   $$
                     Z=\sum_{\alpha\in A^u} Z^{G_\alpha}
   $$
   over $E$. This argument uses an embedding of the original module. Mere occurrence as a composition factor gives no such implication.

2. **Finding lines.** Try tuple lengths in increasing order from zero until this rational sum is all of $Z$. Compute stabilizers by scanning $G$ and fixed spaces by linear equations. Take bases of these spaces for one point per orbit and take the orbits of the basis lines. Their spans contain all the displayed spaces. Each basis contributes at most $h^a$ times its point orbit size, as its vectors are fixed by the entire stabilizer. The total is at most $h^a |A|^u$ before closing under $J$. If $u=0$ succeeds, all of $G$ acts trivially on $Z$ and the same construction works.

   For the index on passing to $J$, whenever $|A|\le(h+2)^{O(1)}$ we have $\log |T|\le s^2\log Q=O(\log^2(h+2))$. This inequality for $|A|$ holds even if the search stops at zero. Indeed in the embedded $\operatorname{SL}_j(q)$ of [hyperbolic](3_models.md#3_algebra/3_models::lem::hyperbolic), the first-row subgroup acts nontrivially on $X_K$ by projective faithfulness. Its order is prime to $p$. The proof there with a nontrivial additive character in $K$ gives $h\ge q^{j-1}-1$, with $j-1\ge s/4$. Now apply [linearize](#3_algebra/5_linear::lem::linearize). Normalize lines by their first nonzero coordinate. All searches and rational calculations have the asserted cost. $\blacksquare$

---

## A descent through vector stabilizers

<a id="3_algebra/5_linear::thm::special_linear"></a>`thm::special_linear` << [def::dual](#3_algebra/5_linear::def::dual)

**Theorem (Special linear groups).**
For $G=\operatorname{SL}_s(q)$ a single orbit gives a family of degree one.

**Proof.**

1. **Two kinds of subgroup.** Use [linearize](#3_algebra/5_linear::lem::linearize) on $X^*$. At dimension $j$ maintain a nonzero $E$-subspace $W$ with a genuine action of either $G_j=\operatorname{SL}_j(q)$ or a stabilizer $P_j$ of a nonzero natural vector or covector. Retain the kernel of every quotient used so far. It acts trivially on $W$. Initially take $G_s$ and $W=X^*$. For $j\le2$ discard this last quotient at cost less than $q^3$ and choose any nonzero vector in $W$.

   For $j\ge3$ the stabilizer is $P_j=U\rtimes G_{j-1}$ with $U$ the additive row or column group of dimension $j-1$, by the matrix in a basis adapted to the fixed vector. If a full $G_j$ acts trivially, stop. Otherwise enter $P_j$ at index $q^j-1$ by transitivity on nonzero vectors. In such a paid entry $U$ acts nontrivially, since its conjugates contain all the elementary additions generating $G_j$. If we are already at $P_j$ and $U$ acts trivially, retain $U$ and continue at $G_{j-1}$ without index.

2. **Staying rational.** For nontrivial $U$-action choose a nonzero $\mathbb F_\ell$-linear functional on $\mathbb F_q$ and apply it to the first entry of $U$, giving $\lambda$. Put $U_0=\ker\lambda$. Over $K$ all $t=q^{j-1}-1$ nontrivial characters of $U$ have a common positive multiplicity $b$. Indeed the dot product followed by the chosen functional parametrizes all characters after choosing a primitive $\ell$-th root, and $G_{j-1}$ acts transitively on the nonzero parameters. In $W$ take
   $$
           W'=W^{U_0}\cap\ker\left(|U|^{-1}\sum_{u\in U}\rho(u)\right).
   $$
   Here $\rho$ denotes the current genuine action. The average removes the trivial character. The other characters trivial on $U_0$ are the $\ell-1$ nonzero multiples of $\lambda$. By invariance of ranks under extension,
   $$
          0<\dim W'=(\ell-1)b,\qquad t\le(\ell-1)\dim W/\dim W'.
   $$
   The stabilizer of $\lambda$ in the complement is a $P_{j-1}$ and preserves $W'$. Retain $U_0\rtimes P_{j-1}$ at index $\ell t$ and continue on $W'$ with quotient $P_{j-1}$.

3. **Index.** A nontrivial step including any paid entrance has index at most
   $$
      \ell t^3\le \ell^4(\dim W/\dim W')^3,
   $$
   since $q^j-1\le(q^{j-1}-1)^2$ for $j\ge3$. The dimension ratios telescope. The final vector is fixed by a subgroup of index at most $\ell^{4s}q^3 h^3$. The first row at the initial step gives $h\ge q^{s-1}-1$, so the index is polynomial in $h$. Its projective line has at most this many inner images. Closing under $J$ still costs a polynomial by [linearize](#3_algebra/5_linear::lem::linearize). This nonzero orbit spans by irreducibility of the dual, as the annihilator of a proper invariant dual space would be invariant in $X$. All subgroups and averages use the listed model, and no extension-field vector has to be found. $\blacksquare$
