---
namespace: 5_positions/10_kernels
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/1_fields.md
  - ../3_algebra/2_solvable.md
  - ../3_algebra/4_affine.md
  - 9_named.md
---

# Passing to an image through a central kernel

Scalar discrepancies are harmless for subspace comparison. Central elements of the label group, however, need not have scalar lifts. First make their lifts commute with the whole current group. Then splitting the eigenvalues makes them scalar on each irreducible endpoint.

<a id="5_positions/10_kernels::def::image"></a>`def::image` << [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Definition (Kernel data).**
In a cyclic comparison under $H$ suppose we have a homomorphism $\pi:H\to H'$ onto a supplied image, with kernel $N_1$, and a normal $p$-subgroup $D$ of $H$ contained in $N_1$. Suppose
$$
                    N_1/D\le Z(H/D),\qquad |N_1/D|\le M .
$$
Maps, kernels and lifts are available on the given permutation presentations. Here and below a request on a subgroup of $H'$ may also be made on its full preimage under a supplied surjection from a new group. The action inflates, and the answer projects with no extra calls.

---

<a id="5_positions/10_kernels::lem::commutators"></a>`lem::commutators` << [def::image](#5_positions/10_kernels::def::image)

**Lemma (Commuting lifts after restriction).**
In an irreducible projective subspace call under $L\le H$ the group $D\cap L$ acts projectively trivially. There is a computable normal $L_0\trianglelefteq L$ with $[L:L_0]\le M$ such that the lifts of $N_1\cap L_0$ commute with all lifts of $L_0$.

**Proof.**

1. **The normal $p$-group.** Work in the finite group of pairs of labels and all their matrix lifts over the current field $K$. Above $D\cap L$ this is an extension by the central group of scalars of order prime to $p$. A Sylow $p$-subgroup maps isomorphically onto $D\cap L$ and generates the preimage together with those scalars. It is therefore normal in that preimage and unique. The whole lift group normalizes it. Its action on the vectors has a nonzero fixed vector by counting orbits modulo $p$. The fixed space is invariant under all lifts, so it is the full space by irreducibility.

2. **Scalar commutators.** Put $A=(N_1\cap L)/(D\cap L)$, central in $L/(D\cap L)$. Commuting a lift of $g\in L$ with a lift of $a\in A$ now gives a scalar. The value is independent of choices and is multiplicative in both arguments because all these commutators are central. Thus $L$ maps to $\operatorname{Hom}(A,K^\times)$. There are at most $|A|$ characters. Indeed distinct characters are linearly independent as functions on $A$, by translating a shortest dependence by an element distinguishing two of them and subtracting a multiple.

   Evaluate on generators of $A$ and traverse this image using lifts from $L$. Its kernel $L_0$ has the required index and commutation property, with a transversal computed in time polynomial in $M$ and the data. The group of all scalar lifts in step 1 need never be listed. $\blacksquare$

---

<a id="5_positions/10_kernels::lem::eigenvalues"></a>`lem::eigenvalues` << [def::image](#5_positions/10_kernels::def::image)

**Lemma (One splitting extension).**
On the group $L_0$ in [commutators](#5_positions/10_kernels::lem::commutators) an extension of $K$ of degree at most $M^2$ suffices to split the eigenvalues of lifts of the entire remaining kernel. It can be constructed in time polynomial in $M$ and the data.

**Proof.**

Let $\ell=|(N_1\cap L_0)/(D\cap L_0)|$ and $\ell_0$ its prime-to-$p$ part. The $\ell$-th power of every kernel lift is scalar by [commutators](#5_positions/10_kernels::lem::commutators). Its eigenvalues therefore satisfy $X^{\ell_0}=c$ for a nonzero $c\in K$, using inverse Frobenius in $K$. Write $q=|K|$.

Choose $1\le u\le\ell_0$ with $q^u\equiv1\bmod\ell_0$, taking $u=1$ if $\ell_0=1$. Over degree $u$ all $\ell_0$-th roots of unity are present. The $q^u$-power map on each set of roots now multiplies by a fixed such root of unity. Its $\ell_0$-th iterate fixes all of them.

Use [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) to construct a degree $u\ell_0$ extension or adjoin roots of the generator polynomials successively, all inside the displayed common field. In the latter construction every kernel lift also splits, since the generators commute and are simultaneously triangularizable over a splitting field. One can see this by successively restricting the commuting family to a common nonzero eigenspace, then passing to the quotient by a common eigenline. Products up to scalars remain triangular. No diagonalizability is required. $\blacksquare$

---

<a id="5_positions/10_kernels::thm::kernel"></a>`thm::kernel` << [def::image](#5_positions/10_kernels::def::image), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Theorem (Dimension cost of a kernel).**
With [image](#5_positions/10_kernels::def::image), a cyclic comparison of prime dimension $m$ reduces to cyclic comparisons on subgroups of $H'$ of total prime dimension at most $M^3m$, including all translates. Other work is polynomial in $M$ and the current data. The answer is the full coset in $H$ with the required unit.

**Proof.**

1. **Restriction and extension.** Apply [dimension](9_named.md#5_positions/9_named::thm::dimension) once. In each resulting irreducible projective comparison under $L$ use [commutators](#5_positions/10_kernels::lem::commutators). Treat the at most $M$ right cosets of $L_0$ separately, translating the target by the chosen inverse. Extend the two subspaces as in [eigenvalues](#5_positions/10_kernels::lem::eigenvalues) at a factor at most $M^2$ in prime dimension. Equality before extension is equivalent to equality afterwards by the rank criterion.

2. **Direct endpoints.** Repeat the subspace procedure of [projection](9_named.md#5_positions/9_named::lem::projection) on each extended problem. On its direct branches the surviving kernel lifts still commute with the current lifts and have split eigenvalues. Both statements pass to invariant subspaces and quotients, and scalar changes in the chosen field do not matter. At an irreducible endpoint every such kernel lift has a nonzero eigenspace invariant under all current lifts. Hence it is scalar. The projective action factors through the image. Compute its matrices by lifting generators, use [stack](9_named.md#5_positions/9_named::lem::stack) there and pull the entire answer back.

3. **Affine endpoints.** A section comparison in [projection](9_named.md#5_positions/9_named::lem::projection) can change the field back to the prime field. Use [affine](9_named.md#5_positions/9_named::lem::affine), solving the translation and nonprincipal cases on the original labels. Any remaining problem is genuine simple linear vector transport under some $L_1\le L_0$. Its normal $p$-subgroup $D\cap L_1$ acts trivially by the fixed-vector argument. The remaining kernel acts by elements of the endomorphism field by centrality. Use that field as scalars by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). Its degree times the new dimension equals the old prime dimension.

   Handle zeros directly. For nonzero vectors compare lines over this field in the image by [stack](9_named.md#5_positions/9_named::lem::stack). Lift the solution coset to $L_1$ with its kernel. Impose the actual scalar by [line](../3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line) on the original genuine action in the new field coordinates. Each step therefore fits the charge of its affine problem.

4. **Restoration.** The second subspace procedure respects the sum of charges by [projection](9_named.md#5_positions/9_named::lem::projection). Only the index and the extension degree increase the total, by at most $M\cdot M^2$. Merge over the cosets and restore all earlier representatives. Operations and unit recovery on the initial group use [operations](9_named.md#5_positions/9_named::lem::operations). Restrictions of $\pi$ and any further surjection in [image](#5_positions/10_kernels::def::image) use full preimages, so every actual solution survives. $\blacksquare$
