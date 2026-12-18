---
namespace: 11_bounds/3_small
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../3_algebra/4_affine.md
  - ../7_vectors/4_sources.md
  - ../7_vectors/5_entries.md
  - ../7_vectors/6_affine.md
  - ../10_abelian/2_homogeneous.md
---

# Intersection at small logarithmic order

A top of small logarithmic order, apart from a cyclic normal subgroup, can be treated directly. To avoid a circular call to the general intersection algorithm we first handle short requests over an irreducible linear group of small dimension.

## Agreement on permuted factors

<a id="11_bounds/3_small::lem::layers"></a>`lem::layers` << [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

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

<a id="11_bounds/3_small::lem::irreducible"></a>`lem::irreducible` << [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Lemma (A faithful irreducible linear image).**
Suppose a permutation quotient $L\in\widehat\Gamma_d$ is given with a faithful irreducible representation of dimension $m$ over $\mathbb F_p$, where
$$
                       m,p\le(d+2+\log N)^{O(1)} .
$$
Every short request over $L$ can be solved in $2^{O(\mathsf F(d))}N^{O(1)}$ time without a recursive intersection routine.

**Proof.**

1. **Splitting.** Begin with one summand and the full group. On the stabilizer image of a representative summand use the construction of [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic) with trivial top and this very image as the kernel. If it gives a nonhomogeneous restriction, use [blocks](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::def::blocks) and carry the decomposition to the other summands by transporters. A different transporter differs by a stabilizer which permutes the new summands. Thus the resulting direct sum is permuted transitively by the original group. The new stabilizer image on a summand is irreducible, since translates of a proper nonzero submodule would give a proper nonzero submodule of the preceding space.

   Continue with one representative. Its dimension at least halves in a split. At termination there are $b\le m$ summands of dimension $u=m/b$. Write $J$ for the stabilizer image on one. Transporters give an embedding $L\hookrightarrow J\wr S_b$ because the original action is faithful.

   To see the embedding explicitly, let $r_j$ take the first final summand to the $j$-th, with $r_1=1$. The transition of $g$ from $j$ to $j^g$ in the chosen coordinates is the image of $r_j g r_{j^g}^{-1}$ in $J$. For a product the two intermediate transporters cancel. If all transitions and the permutation of summands are trivial, the matrix is the identity on their direct sum. Faithfulness then gives $g=1$.

2. **A small faithful quotient.** Keep the cyclic normal subgroup $A\le J$, its centralizer $D=C_J(A)$, and the subgroups $B_i$ constructed at the final step of [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic). Here $[J:D]\le u$, each $B_i$ is normal in $J$, and $C_D(A\prod_i B_i)=A$. The proof gives

   $$
             \prod_{B_i/A\ {\rm elementary}} |B_i/A|\le u^2,
             \qquad \sum_{B_i/A=T_i^{a_i}\ {\rm nonabelian}}a_i\le\log u .
   $$

   Use the action on cosets of $D$ and on the factors $B_i/A$ by conjugation. Use the elements of the elementary factors and $a_i$ copies of $Y(T_i)$ for a nonabelian layer by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). These detect the entire action on the simple factors, including their permutation. For the elementary factors list only the quotients themselves. The degree, allowing a dummy point, is at most

   $$
                           u+u^2+3d(\log d)\log u+1 .
   $$

   The sum of the orders of the nontrivial elementary factors is bounded by their product, with the empty sum treated as zero.

   Let $E$ be the kernel of this joint action. Since $A$ is central in $D$ and $D$ is normal in $J$, one has $A\le E\le D$.

   For $g\in E$ and $b_0\in B_i$ put $\delta_g(b_0)=b_0^{-1}b_0^g\in A$. Centrality of $A$ in $B_i$ makes this a homomorphism on $B_i$, and $g\in D$ makes it trivial on $A$. Since $\delta_{gh}(b_0)=\delta_h(b_0)\delta_g(b_0)^h$ and $h\in E$ fixes $A$ pointwise, these maps define an injection
   $$
             E/A\hookrightarrow\prod_i\operatorname{Hom}(B_i/A,A).
   $$
   Indeed their common kernel in $E$ is $C_D(A\prod_i B_i)=A$.

   A perfect quotient contributes only the trivial map. An elementary quotient contributes at most its order by cyclicity of $A$. Hence $|E/A|\le u^2$. Compute the quotient by generator images and list it by orbit search.

3. **Three tests.** Take full preimages and use the embedded action of $(L\times Z)\wr W$ with $bq$ copies of $J$. Include separate points for the outer blocks, the summands, and the faithful domains of the $Z$ components. In each test act through the image of the current subgroup of pairs. The ambient wreath product supplies coordinates only.

   Use [agreement](../2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement) on the indicated permutation image, including the $J/E$ domain in each summand. Solve that image intersection by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). The two entries of each retained pair have the same outer permutation, $Z$-coordinates and summand permutations. Their difference is a tuple in $E^{bq}$. Translation and conjugation in these coordinates are given by the embedding. All subsequent tests are on the coset of pairs just obtained, even when the actual group realizes only some tuples.

   Next impose equality modulo $A^{bq}$ by part 1 of [layers](#11_bounds/3_small::lem::layers) on the copies of $E/A$. Finish by part 2 on the cyclic copies of $A$. The prime divisor assumption follows from [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section), since $J$ is a section of $L$. At these two steps the independent factors can be taken in the containing wreath action, and the actual candidates remain the previously constrained pairs.

   In the first test the degree is at most $q$ times the sum of the $Z$-degree, the $b$ summand labels, one outer label and $b$ copies of the displayed domain for $J/E$. In the next tests the degrees are at most $bq u^2$ and $bq d$. All these quantities and their squares are $\mathfrak{s}(d,N)^{O(1)}$ since $bu=m$ and $q\le(d+2)^{O(1)}$.

   The number of tests is polynomial since $\log|A|$ is bounded by the log order of the cover. Apply [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) with the string exponent chosen in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes) and retain the coupled pair at every step. The construction of the summands and the subgroup data uses only the subgroup and module operations of [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic) and [blocks](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::def::blocks). The three tests use small permutation images or explicit strings. None calls the general intersection algorithm. $\blacksquare$

---

## Short requests over a small quotient

<a id="11_bounds/3_small::thm::small"></a>`thm::small` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Theorem (Small log order up to a cyclic normal group).**
Suppose $H\in\widehat\Gamma_d$ has a supplied cyclic normal subgroup $A$, possibly trivial, with
$$
                        \log |H/A|\le (d+2+\log N)^{O(1)} .
$$
Given an implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) with exponent $\mathsf F(d)$, internal intersection in $H$ and all short requests over $H$ take
$$
                     2^{O(\mathsf F(d))}N^{O(1)}
$$
bit operations, with no recursive intersection calls.

**Proof.**

1. **Ordinary intersection when $A=1$.** Begin with the direct product of the two input cosets. Use a chief series of $H$ from [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). At every step keep exactly the coset of pairs agreeing modulo the current normal subgroup $D$, and descend to the next term $D'$.

   If $D/D'=T^b$ is nonabelian, the pairs agree modulo $D'$ exactly when they induce identical conjugation on $D/D'$. Indeed $a^{-1}b_0\in D$ for a retained pair $(a,b_0)$, and $D/D'$ is centerless. The faithful action on $b$ copies of $Y(T)$ has degree at most $3bd\log d$ by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Here $b\le\log|H|$, so [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) applies to the diagonal on the retained pair. Only the actual conjugation image is needed.

   If $D/D'$ is elementary abelian, the pair action of [layers](#11_bounds/3_small::lem::layers) on the layer is affine over a prime field with $p\le d$. Pull the identity target back through the paired representative. On the homogeneous subgroup take one simple linear quotient and the translation image of its linear kernel, as in [simple_quotients](../3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients) and [translation_kernel](../3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel). A full translation image gives a direct correction. For zero translation image the affine action descends to the faithful irreducible linear image $L$.

   To supply a source let $\pi:Y\to H$ be the permutation presentation on $a$ points. In $Y\times Y$ on two disjoint copies take the elementary abelian normal section
   $$
                    \frac{\pi^{-1}(D)\times1}{\pi^{-1}(D')\times1}
                      \simeq D/D' .
   $$
   For pairs agreeing modulo $D$ the linear part on this section is conjugation by the first coordinate. Indeed the map of [layers](#11_bounds/3_small::lem::layers) is conjugation by that coordinate followed by translation by the difference. The two conjugations agree modulo $D'$ since $D/D'$ is abelian. Restrict the action of $Y^2$ to the full preimage of the current subgroup of pairs. Pass to the current simple quotient and to its faithful image. By [inherit](../7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit) the source still has degree $2a$, even after earlier successful restrictions.

   This $L$ is a section of the paired group and belongs to $\widehat\Gamma_d$. Its simple dimension is at most $\log|H|$ and $p\le d$. Apply [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) to the descended action **over $L$**, using the source just described. Solve all its short requests directly by [irreducible](#11_bounds/3_small::lem::irreducible). Use a size bound including the current cover and the original input size. Thus no appeal to the present theorem occurs in solving the requests. Pull the answer back to the paired coset and continue in the remaining submodule with its new subgroup.

   Over the series the total dimension spent on elementary layers is at most $\log|H|$. The cover generators stay compressed on the same pair of domains. A restriction uses the subgroup of the returned coset once. At the end project the agreeing pairs to either member.

2. **Wreath products and a cyclic kernel.** In $H\wr W$ use [agreement](../2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement) on the quotient by $A^q$. The quotient is $(H/A)\wr W$ of log order at most $q\log|H/A|+q\log(q+1)$, so the preceding case applies. The retained pairs agree on the block permutation. Their remaining differences lie in the $q$ cyclic copies of $A$, to which part 2 of [layers](#11_bounds/3_small::lem::layers) applies on at most $qd$ points per step. This is polynomial in $d+2$ even if $q>d$. The class condition uses the supplied $W$, also in the quotient. Project the equal pairs to obtain the answer.

   In a short request split off $Z\wr W$ using [paired](../2_groups/3_services.md#2_groups/3_services::lem::paired). Its diagonal test uses [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) on the square of a domain of at most $q(\deg Z+1)$ points. This preserves the coupling, covers all sections by full preimages, and includes ordinary intersection by choosing $q=1$, $Z=1$. The number and sizes of the inner calls are polynomial in $N$ and $\mathfrak{q}_d$. Enlarging $N$ to $\mathfrak{q}_d^{O(1)}N^{O(1)}$ in a bound on a logarithm keeps it polynomial in $d+2+\log N$.

   The number of occurrences just counted is independent of the ordinary local work allowance. The direct string tests cost $2^{O(\mathsf F(d))}N^{O(1)}$ per occurrence by [irreducible](#11_bounds/3_small::lem::irreducible) and [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). The affine calls add $2^{O(\mathsf F(d))}N^{O(1)}$ per occurrence. Apply [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) to obtain the claim. $\blacksquare$
