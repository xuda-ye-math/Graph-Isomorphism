---
namespace: 10_bounds/3_small
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/3_services.md
  - ../6_vectors/6_affine.md
  - ../9_abelian/2_homogeneous.md
---

# Intersection at small logarithmic order

A top of small logarithmic order, apart from a cyclic normal subgroup, can be treated directly. To avoid a circular call to the general intersection algorithm we first handle short requests over an irreducible linear group of small dimension.

## Agreement on permuted factors

<a id="10_bounds/3_small::lem::layers"></a>`lem::layers` << [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Lemma (Permuted kernel factors).**
Consider a coset of pairs $(a,b)$ in a presented group with a known normal kernel $J^h$ whose coordinates and their projections are available. Conjugation permutes its factors by isomorphisms. Suppose the pairs agree modulo this kernel.

1. If $J$ is listed, agreement can be imposed by binary string transport on $h|J|$ points and polynomial preparation.
2. If $J$ is cyclic with prime divisors at most $d$, it suffices to use at most $\log|J|$ string tests on domains of size at most $hd$, with polynomial preparation on the covers.

**Proof.**

1. **Identity tuple.** When $J=1$, all retained pairs already agree. Otherwise use the action of agreeing pairs on the kernel by

   $$
                     z\longmapsto a^{-1}zb=z^a(a^{-1}b).
   $$

   It is a right action by simultaneous multiplication of pairs. It consists of a permutation of factors together with a local isomorphism followed by translation in each coordinate. Hence it acts on the disjoint union of the $h$ copies of $J$. The identity tuple is encoded by the subset of identity points. Its preservation is equivalent to $a=b$.

   Explicitly, if $a$ moves index $i$ to $j$, let $\theta_{i,a}:J_i\to J_j$ be its conjugation isomorphism and write $e=a^{-1}b$. The map on the disjoint union sends $(i,x)$ to $(j,\theta_{i,a}(x)e_j)$. It is bijective. Applying first $(a,b)$ and then $(c,d)$ to a tuple gives $c^{-1}(a^{-1}z b)d=(ac)^{-1}z(bd)$, so the maps compose with the pair law. The identity subset has one point in each fiber. It maps to the points of the tuple $e$ and is preserved exactly when every $e_j=1$.

   The pair coset lies in the group of agreeing pairs, since its homogeneous subgroup is obtained by differences. Compute this action on the subgroup and representative, impose the binary condition, and pull the entire coset back. This argument also applies to correlated pairs in a subgroup of the ambient group.

2. **Power filtration.** If a prime $l$ divides the common order take the subgroup of $l$-th powers in every copy. These characteristic subgroups are transported to one another. In a cyclic group the power map has kernel of size $l$ and image of index $l$. Power the given generators, using commutativity, and enumerate only the quotient of order $l$ in each coordinate. Use part 1 on these quotient copies. The surviving paired coset agrees modulo the smaller direct product, so repeat with that product.

   Compute the order on a cover by its subgroup and denominator orders. If the common permutation cover has degree $s$, all its prime divisors are at most $s$ by Lagrange's theorem. Trial division up to $\min(d,s)$ thus suffices under the stated prime bound. In particular this preparation is polynomial in the cover data even for a large supplied $d$. Each step reduces $|J|$ by a factor of at least two, giving at most $\log|J|$ steps. $\blacksquare$

---

## The linear image

<a id="10_bounds/3_small::lem::irreducible"></a>`lem::irreducible` << [1_groups/3_services::def::wreath](../1_groups/3_services.md#1_groups/3_services::def::wreath)

**Lemma (A faithful irreducible linear image).**
Suppose a permutation quotient $L\in\widehat\Gamma_d$ is given with a faithful irreducible representation of dimension $m$ over $\mathbb F_p$, where
$$
                       m,p\le(d+2+\log N)^{O(1)} .
$$
Every short request over $L$ can be solved in $F_d^{O(1)}N^{O(1)}$ time without a recursive intersection routine.

**Proof.**

1. **Splitting.** Begin with one summand and the full group. On the stabilizer image of a representative summand use the construction of [cyclic](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::cyclic) with trivial top and this very image as the kernel. If it gives a nonhomogeneous restriction, use [blocks](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::def::blocks) and carry the decomposition to the other summands by transporters. A different transporter differs by a stabilizer which permutes the new summands. Thus the resulting direct sum is permuted transitively by the original group. The new stabilizer image on a summand is irreducible, since translates of a proper nonzero submodule would give a proper nonzero submodule of the preceding space.

   Continue with one representative. Its dimension at least halves in a split. At termination there are $b\le m$ summands of dimension $u=m/b$. Write $J$ for the stabilizer image on one. Transporters give an embedding $L\hookrightarrow J\wr S_b$ because the original action is faithful.

   To see the embedding explicitly, let $r_j$ take the first final summand to the $j$-th, with $r_1=1$. The transition of $g$ from $j$ to $j^g$ in the chosen coordinates is the image of $r_j g r_{j^g}^{-1}$ in $J$. For a product the two intermediate transporters cancel. If all transitions and the permutation of summands are trivial, the matrix is the identity on their direct sum. Faithfulness then gives $g=1$.

2. **A small faithful quotient.** Keep the cyclic normal subgroup $A\le J$, its centralizer $D=C_J(A)$, and the subgroups $B_i$ constructed at the final step of [cyclic](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::cyclic). Here $[J:D]\le u$, each $B_i$ is normal in $J$, and $C_D(A\prod_i B_i)=A$. The proof gives

   $$
             \prod_{B_i/A\ {\rm elementary}} |B_i/A|\le u^2,
             \qquad \sum_{B_i/A=T_i^{a_i}\ {\rm nonabelian}}a_i\le\log u .
   $$

   Use the action on cosets of $D$ and on the factors $B_i/A$ by conjugation. Use the elements of the elementary factors and $a_i$ copies of $\Delta(T_i)$ for a nonabelian layer by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). The degree, allowing a dummy point, is at most

   $$
                           u+u^2+P^{512}\log u+1 .
   $$

   The sum of the orders of the nontrivial elementary factors is bounded by their product, with the empty sum treated as zero.

   Let $E$ be the kernel of this joint action. Since $A$ is central in $D$ and $D$ is normal in $J$, one has $A\le E\le D$.

   For $g\in E$, $b_0\in B_i$, the difference $b_0^{-1}b_0^g$ lies in $A$. As $A$ is fixed pointwise by $E$ and is central in $B_i$, these differences are homomorphisms $B_i/A\to A$ and jointly give a homomorphism on $E$ with kernel $A$.

   For example set $\delta_g(b_0)=b_0^{-1}b_0^g$. Since this lies in the central subgroup $A$ of $B_i$, one has $\delta_g(b_0 b_1)=\delta_g(b_0)\delta_g(b_1)$. Also $\delta_{gh}(b_0)=\delta_h(b_0)\delta_g(b_0)^h$ and the last action is trivial because $h\in E\le D$. The joint kernel is $C_D(A\prod_i B_i)=A$. Thus we can count $E/A$ using just the homomorphisms out of the layer quotients.

   A perfect quotient contributes only the trivial map. An elementary quotient contributes at most its order by cyclicity of $A$. Hence $|E/A|\le u^2$. Compute the quotient by generator images and list it by orbit search.

3. **Three tests.** Take full preimages and use the embedded action of $(L\times Z)\wr S_q$ with $bq$ copies of $J$. Include separate points for the outer blocks, the summands, and the faithful domains of the $Z$ components. In each test act through the image of the current subgroup of pairs. The ambient wreath product supplies coordinates only.

   First test agreement on these points and the displayed faithful action of $J/E$ in each summand. The two elements then differ by a tuple in $E^{bq}$ in the ambient action, regardless of the relations among their coordinates. Translation and conjugation in these coordinates are computable by the embedding, so full independent preimages in $L$ are unnecessary.

   More precisely, begin with the direct product of the two input cosets. Map its pairs into the square of the indicated permutation image and intersect with the diagonal. Pull back this entire coset of pairs. A difference of the two coordinates of a surviving pair has trivial outer permutation, trivial $Z$-coordinates and trivial permutation of the summands within each block. At every summand its remaining matrix has trivial image on the domain for $J/E$, hence lies in $E$. These are necessary coordinate conclusions even if the original group realizes only some tuples in $E^{bq}$.

   Next impose equality modulo $A^{bq}$ by part 1 of [layers](#10_bounds/3_small::lem::layers) on the copies of $E/A$. Finish by part 2 on the cyclic copies of $A$. The prime divisor assumption follows from [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section), since $J$ is a section of $L$. At these two steps the independent factors can be taken in the containing wreath action, and the actual candidates remain the previously constrained pairs.

   In the first test the degree is at most $q$ times the sum of the $Z$-degree, the $b$ summand labels, one outer label and $b$ copies of the displayed domain for $J/E$. In the next tests the degrees are at most $bq u^2$ and $bq d$. All these quantities and their squares are $P^{O(1)}(1+\log N)^{O(1)}$ since $bu=m$ and $q\le d$. The number of tests is polynomial since $\log|A|$ is bounded by the log order of the cover. Apply [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) and retain the coupled pair at every step. $\blacksquare$

---

## Short requests over a small quotient

<a id="10_bounds/3_small::thm::small"></a>`thm::small` << [1_groups/3_services::def::wreath](../1_groups/3_services.md#1_groups/3_services::def::wreath), [1_groups/1_presentations::def::intersection](../1_groups/1_presentations.md#1_groups/1_presentations::def::intersection)

**Theorem (Small log order up to a cyclic normal group).**
Suppose $H\in\widehat\Gamma_d$ has a supplied cyclic normal subgroup $A$, possibly trivial, with
$$
                        \log |H/A|\le (d+2+\log N)^{O(1)} .
$$
Internal intersection in $H$ and all short requests over $H$ take $F_d^{O(1)}N^{O(1)}$ time.

**Proof.**

1. **Ordinary intersection when $A=1$.** Begin with the direct product of the two input cosets. Use a chief series of $H$ from [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). At every step keep exactly the coset of pairs agreeing modulo the current normal subgroup $D$, and descend to the next term $D'$.

   If $D/D'=T^b$ is nonabelian, the pairs agree modulo $D'$ exactly when they induce identical conjugation on $D/D'$. Indeed $a^{-1}b_0\in D$ for a retained pair $(a,b_0)$, and $D/D'$ is centerless. The faithful action on $b$ copies of $\Delta(T)$ gives a small diagonal test by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic), since $b\le\log|H|$.

   If $D/D'$ is elementary abelian, the pair action of [layers](#10_bounds/3_small::lem::layers) on the layer is affine over a prime field with $p\le d$. Pull the identity target back through the paired representative. On the homogeneous subgroup take one simple linear quotient and the translation image of its linear kernel, as in [simple_quotients](../6_vectors/6_affine.md#6_vectors/6_affine::lem::simple_quotients) and [translation_kernel](../6_vectors/6_affine.md#6_vectors/6_affine::lem::translation_kernel). A full translation image gives a direct correction. For zero translation image the affine action descends to the faithful irreducible linear image $L$.

   This $L$ is a section of the paired subgroup and belongs to $\widehat\Gamma_d$. Its dimension is at most $\log|H|$. Apply the small dimension alternative of [vector](../6_vectors/6_affine.md#6_vectors/6_affine::thm::vector), solving all its short requests over $L$ directly by [irreducible](#10_bounds/3_small::lem::irreducible). This uses no appeal to the present theorem. Pull the full answer back to the paired coset and continue in the remaining submodule with the new subgroup. The total dimension spent is at most $\log|H|$. At the end of the series project the agreeing pairs onto either member. All lists stay compressed on the original pair of covers.

   The dependency here is finite. The current intersection uses the relative vector procedure on a simple linear image. That procedure issues short intersection requests. The preceding irreducible-image lemma answers each such request by an embedding, binary strings and cyclic quotients. Its use of the cyclic-or-split lemma concerns only linear and group operations and never calls the structural intersection routine. Hence this step supplies a terminating algorithm for the current layer.

2. **Wreath products and a cyclic kernel.** The log order of $(H/A)\wr S_q$ is at most $d\log|H/A|+d\log(d+1)$. Thus ordinary intersection there uses the case just proved. For $H\wr S_q$, first impose that quotient equality, lifting the representative and subgroup generators in pairs and adjoining the two individual kernels. Then apply part 2 of [layers](#10_bounds/3_small::lem::layers) to the $q$ copies of $A$.

   Indeed $((H/A)\wr S_q)$ is the quotient by the normal kernel $A^q$. The quotient log order is polynomial in $d+2+\log N$ by the assumption and $q\le d$. The first test retains agreement in that quotient, including the block permutation. The remaining differences are in the $q$ cyclic factors, to which the previous filtration applies. The two individual projection kernels are included when lifting so that no possible correction is lost.

   In a short request split off $Z\wr S_q$ using [paired](../1_groups/3_services.md#1_groups/3_services::lem::paired). Its diagonal test uses [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). This preserves the coupling, covers all sections by full preimages, and includes ordinary intersection by choosing $q=1$, $Z=1$. The number and sizes of the inner calls are polynomial in $N$ and $P$. Enlarging $N$ to $P^{O(1)}N^{O(1)}$ in a bound on a logarithm keeps it polynomial in $d+2+\log N$. This gives the asserted cost. $\blacksquare$
