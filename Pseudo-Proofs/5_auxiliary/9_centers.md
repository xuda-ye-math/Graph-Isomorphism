---
namespace: 5_auxiliary/9_centers
imports:
  - ../1_groups/1_presentations.md
  - ../2_algebra/1_fields.md
  - ../4_positions/2_lifts.md
  - 2_tables.md
  - 6_projections.md
  - 8_prescriptions.md
---

# Operator tests at moving centers

An independent change of basis at each center need not be independent of the chosen permutation label. A single table handles the simultaneous label constraint. For a failed local test we remove one whole part of the letters before requesting an exact comparison.

## Local coordinates

<a id="5_auxiliary/9_centers::def::centers"></a>`def::centers` << [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation), [2_algebra/1_fields::def::field_data](../2_algebra/1_fields.md#2_algebra/1_fields::def::field_data)

**Definition (Operator data on a transitive set).**

Let $G=G_1\times G_2\times G_3$ on disjoint parts of $s$ letters, each of size between $s/4$ and $s/2$, including assigned fixed letters. Let $I$ be a transitive set of $u$ centers.

Fix $i\in I$, let $H$ be the stabilizer of $i$ in $G$, and fix $g_j\in G$ carrying $i$ to $j$, with $g_i=1$. For $j^g=l$ write
$$
                              h=g_j g g_l^{-1}\in H .
$$
Maps on all centers are written in these coordinates. Intermediate $g_l$ cancel under composition.

In particular the labels taking $j$ to $l$ are in bijection with $H$ via $h\mapsto g_j^{-1}h g_l$. This uses the stabilizer of the chosen center, which can involve several of the factors $G_1,G_2,G_3$ simultaneously.

Let $K$ be a finite field, $\gamma$ a field action of $H$ and $D$ a genuine semilinear $H$-module of dimension $a$ over $K$ with that field motion.

Use $K$-linear operator maps $\varepsilon_j,\varepsilon'_j:D\to C=\operatorname{Mat}_p(K)$ sharing an $H$-fixed vector evaluating to the identity in all of them. At least one source map has a nonscalar value. At label $g$ seek independently for each $j$ an invertible $\gamma_h$-semilinear map $S_j$ satisfying
$$
                      \varepsilon_j(v)S_j=S_j\varepsilon'_l(v^h).
$$
The source version replaces $\varepsilon'$ by $\varepsilon$. A full relaxation retains a subgroup of source lifts above all $G$ and a right coset of target lifts, containing all respective actual solutions with their maps. Its kernel is $\prod_j A_j^\times$ for proper unital $K$-subalgebras $A_j<C$. They contain all singular as well as invertible source intertwiners at the local identity. Source lifts conjugate $A_j$ onto $A_{j^g}$. Supply source lifts for generators and a target lift over the identity.

---

<a id="5_auxiliary/9_centers::lem::local"></a>`lem::local` << [def::centers](#5_auxiliary/9_centers::def::centers)

**Lemma (One common test).**

One may work in $V=\operatorname{Hom}_K(D,C)$ with $x_j=\varepsilon_j$, $y_j=\varepsilon'_j$ or in any subspace stable under the actions below and containing all these vectors. The actual equations and either of the one-sided subspace tests below have the following rule. Full success for every local label on every ordered pair gives simultaneous source and target lifts. A single failed label permits a terminating restriction by a compatible table of exact local answers.

**Proof.**

1. **Semilinear action.** Write $A=R_C$ and $B=L_C$ for right and left pointwise multiplication. Define
   $$
                (z\rho(h))(v)=\gamma_h\bigl(z(v^{h^{-1}})\bigr).
   $$
   This is linear in $v$ and gives a genuine semilinear right action in $z$. It conjugates both coefficient actions by the same entrywise field map. Evaluation $\lambda$ at the common fixed vector satisfies the identity condition of [anchor](8_prescriptions.md#5_auxiliary/8_prescriptions::def::anchor) with $\lambda(z\rho(h))=\gamma_h(\lambda(z))$. Writing the local map as $\gamma_h$ followed by a matrix $S$, the equation is
   $$
                              S^{-1}(x_j\rho(h))S=y_l .
   $$
   The local pairs multiply by $(h,S)(k,R)=(hk,\gamma_k(S)R)$. Either one-sided action $\rho(h)R_S$ or $\rho(h)L_{S^{-1}}$ respects the same law. The tests we use transport specified subspaces by one of these actions.

   For example, for a row $u$ the first map sends it to $\gamma_h(u)S$. Applying the second gives $\gamma_{hk}(u)\gamma_k(S)R$. Hence the field acts on the earlier matrix in the product law. The same calculation on the fixed vector shows why a pair of arbitrary left and right units passing the equation must be inverse to one another.

2. **All ordered pairs.** At each pair it suffices to test $h=1$ from the source to the target and every generator of $H$ from the source to itself, retaining witnesses. Indeed local passes are transports under the indicated pair group, and their projections are cosets when nonempty. With full success, source comparisons between different centers follow by composing through a common target. All centers can choose their witnesses independently over any fixed $g$, so passing systems give the simultaneous lifts and a product kernel.

   On failure compute the exact local coset or empty set for each ordered pair. A local answer $Lr$ becomes

   $$
              g_j^{-1}Lr g_l
                  =(g_j^{-1}L g_j)(g_j^{-1}r g_l)
   $$

   in $G$. This table is compatible. A comparison, an inverse comparison and a third comparison compose at matching endpoints, with the intermediate transfers cancelling. Solve it by [tables](2_tables.md#5_auxiliary/2_tables::lem::tables). A failed local target label excludes at least one element of $G$ by the bijection above. A failed source-generator test also excludes full success, since full target success would imply all the source passes by composing through the target. The resulting restriction retains every actual solution whenever the test was necessary. $\blacksquare$

---

## Choosing a side with fewer letters

<a id="5_auxiliary/9_centers::thm::moving"></a>`thm::moving` << [def::centers](#5_auxiliary/9_centers::def::centers)

**Theorem (Relaxation on moving centers).**

One can reject, give a coset of a proper subgroup of $G$ containing all solution labels, or give a full relaxation. Only the first two outcomes can use recursive requests. There are at most $2^{O(s)}u^4$ exact two-unit requests on at most $3s/4$ letters, over $K$ in dimension at most $p^2a$ with genuine linear permutation actions. The remaining deterministic work takes $2^{O(s)}N^{O(1)}$ bit operations.

**Proof.**

1. **Field kernel and support.** Put $H_0=\ker\gamma$ in $H$, and $X_0=H_0\cap X$ for any subproduct $X$ of the three parts. By cyclicity of finite-field automorphisms and [abelian](6_projections.md#5_auxiliary/6_projections::lem::abelian),
   $$
                 [G:H_0]\le u2^s,\qquad [X:X_0]\le u2^s.
   $$
   Each $X_0$ is normal in $H$. For a bipartition $X,Y$ of the parts, $[H:X_0Y_0]\le(u2^s)^2$. For the three single parts the corresponding index is at most $(u2^s)^3$. Compute $H$ by orbit search, $H_0$ by the action on field bases, and $X_0$ by fixing every letter off $X$ in $H_0$. Use [words](2_tables.md#5_auxiliary/2_tables::lem::words) for representatives and kernels.

   For the index calculation, $[G:H]=u$ and the cyclic image of $H$ has order at most $2^s$. The map from right cosets of $X_0$ in $X$ into right cosets of $H_0$ in $G$ is injective. Also $X_0$ is the intersection of two subgroups normal in $H$, since $X\trianglelefteq G$. For a two-part split,

   $$
          [H:X_0Y_0]\le[G:X_0Y_0]=[X:X_0][Y:Y_0].
   $$

   Neither this inequality nor the corresponding three-part bound assumes that $H$ splits as the product of its projections.

2. **Small image.** On the current space of [local](#5_auxiliary/9_centers::lem::local), if each $\rho(H_0\cap G_i)$ is abelian then $|\rho(H)|\le2^{O(s)}u^3$ by [abelian](6_projections.md#5_auxiliary/6_projections::lem::abelian) and the indices. Enumerate this semilinear image and test the actual equations. For a given $h$, [specified](2_tables.md#5_auxiliary/2_tables::lem::specified) finds the two units or rejects. Evaluation at the fixed vector forces the two units to be inverses. Search in the image gives representatives and kernel generators. Combine passing fibers into their single coset by taking one representative and the generators of the translated fibers.

   Apply [local](#5_auxiliary/9_centers::lem::local). In the full case use the centralizers of the source operator values as the $A_j$. They are conjugate under the source passes. At least one is proper by the nonscalar value, so all are proper. This gives an exact relaxation.

3. **Two nested choices.** Otherwise choose a part $Z$ with nonabelian $\rho(Z_0)$. Use one other part as first side, then include $Z$ in the first side. For either split $X,Y$ form
   $$
                 U=\langle A,\rho(X_0)\rangle_K,\qquad
                 T=\langle B,\rho(Y_0)\rangle_K .
   $$
   They commute elementwise because $X_0,Y_0$ have trivial field motion, and $H$ normalizes both by semilinear conjugation. For $x=x_i$ at least one split has $xU\cap xT$ proper. Otherwise evaluation at $x$ on the larger first-side algebra is injective since an operator killing $x$ kills $xT=V$. The smaller algebra would have the same image and thus equal the larger one. Then $\rho(Z_0)$ lies in the larger and centralizes the smaller, contradicting noncommutativity. Use the strict split.

4. **One-sided tests.** In turn test
   $$
            (x_j T)\rho(h)R_S=y_l T,\qquad
            (x_j U)\rho(h)L_{S^{-1}}=y_l U .
   $$
   They are necessary since the omitted correction is a unit of the omitted algebra and $\rho(h)$ normalizes both algebras. For fixed $h$ the first is equivalent to $(x_j\rho(h))R_S t=y_l$ with $t\in T^\times$, by [units](../4_positions/2_lifts.md#4_positions/2_lifts::lem::units). The other uses $U^\times$. Obtain witnesses by [specified](2_tables.md#5_auxiliary/2_tables::lem::specified).

   If a test fails fullness, compute its exact table as in [local](#5_auxiliary/9_centers::lem::local). For the first test write $h=\sigma\tau r$ with $\sigma\in X_0,\tau\in Y_0$ and $r$ a right coset representative. It becomes
   $$
                   (x_j T)\rho(\sigma)R_{S'}
                        =(y_l\rho(r)^{-1})T
   $$
   for arbitrary invertible $S'$. To see this, move $\rho(r)$ to the far right. The matrix $S$ is changed by an invertible entrywise field automorphism to $S'$. The map $\rho(\tau)$ is a unit of $T$ commuting with $\rho(\sigma)$ and the right multiplication algebra $A$. We can therefore move $\rho(\tau)$ beside $x_jT$ and absorb it there. This proves independence of $\tau$.

   More explicitly, if the successful first components form $Lz\subseteq X_0$, then the successful labels of this branch are $(L\times Y_0)zr$. The fixed $r$ still carries all correlations between the two sides imposed by the original stabilizer. The second test uses the analogous formula with $X_0$ and $Y_0$ interchanged.

   This is one exact two-unit call on $X_0$ with $A,T$. The second test uses $Y_0$ with $B,U$. Each retained action centralizes both its coefficients. Adjoin the omitted subgroup, restore $r$ and combine the local cosets. This costs at most $u^2(u2^s)^2$ requests, each on at most $3s/4$ letters. Return the table answer immediately.

5. **Retaining a proper algebra.** For a fully passing test its local source kernel algebras are, respectively,
   $$
          A_{j,1}=\{a:x_j R_a\in x_j T\},\qquad
          A_{j,2}=\{b:x_j L_b\in x_j U\}.
   $$
   As in [anchor](8_prescriptions.md#5_auxiliary/8_prescriptions::thm::anchor), these conditions express subspace preservation by inclusion and contain all singular source intertwiners. Source lifts conjugate the algebras onto one another, since both actions induce $a\mapsto S^{-1}\gamma_h(a)S$ in $C$. If any algebra for a test is proper, all are proper for that test. Return its relaxation.

6. **Strict decrease.** If both tests pass and all kernel algebras equal $C$, the identity passes give $x_j T=y_l T$ and $x_j U=y_l U$ for every pair. Indeed the correcting units already preserve the respective source spaces. The source tests show both spaces are invariant under $\rho(H)$. Hence $x_jT$ is invariant under $U$ and $x_jU$ under $T$. They coincide since each contains $x_j$. Their common value is independent of $j$ and contains every marked vector. It is proper by step 3.

   Restrict to this space without changing the equations. There are at most $p^2a$ strict decreases and the original actions restrict in fresh bases. No table using recursive calls is formed before a terminating failure. The bounded enumerations and linear operations give the stated work and size. $\blacksquare$
