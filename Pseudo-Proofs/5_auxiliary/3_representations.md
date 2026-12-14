---
namespace: 5_auxiliary/3_representations
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../2_algebra/1_fields.md
---

# A common permutation module for labels

A label orbit for a group on $s$ letters can contain as many as $s!$ points. Its ordinary permutation module can therefore be too expensive to tensor with a second representation. We encode the labels by distinct lines in a space of dimension singly exponential in $s$. The space works for every subgroup and every transitive label set at once.

## Objects that separate subgroups

<a id="5_auxiliary/3_representations::def::coloring"></a>`def::coloring`

**Definition (Oriented ordered coloring).**

On $n$ points take an ordered partition into nonempty classes. Give each class a linear order up to even permutation. For class sizes $n_1,\ldots,n_t$ define the cost
$$
             c=\log\frac{n!}{\prod_i n_i!}.
$$
The stabilizer preserves each class and acts evenly on it. Any two colorings have a common refinement by the nonempty intersections in lexicographic order, oriented arbitrarily. Its stabilizer lies in both stabilizers, since signs multiply on disjoint invariant sets. Its cost is at most the sum of the two costs. For fixed intersection sizes, forgetting the orientations and taking both coarsenings gives an injection into pairs of ordinary ordered colorings of the original sizes.

On disjoint blocks of sizes $b$ we may mark lists of $r\le\min(b,\sqrt b+25)$ points by the colors $1,\ldots,r$, reusing the indices between blocks. Give unmarked points color zero. The contribution of a block to the sum of one plus the color index over all points is $b+r(r+1)/2\le400b$. This still holds for $r=b\le32$. Encoding color $j$ by $j$ ones and a zero shows that the cost is at most $400n$. Every assignment with the same histogram uses the same number of bits and can be recovered in point order.

   The inequality used in this count follows from $r^2\le(\sqrt b+25)^2$ and $r\le b$ for $b\ge1$. The coloring is simultaneous. In different blocks we reuse the colors because the subgroup being tested preserves each block individually. The orientation of a class supplies a parity constraint at no additional multinomial cost. Its two possible values will be counted separately in the final enumeration.

---

<a id="5_auxiliary/3_representations::lem::bottom"></a>`lem::bottom` << [def::coloring](#5_auxiliary/3_representations::def::coloring)

**Lemma (Separation inside the blocks).**

Let $K<J\le S_n$. In each nonsingleton $J$-orbit take all translates of a smallest block of size at least two, allowing the whole orbit. Let $J_0$ be the kernel on the resulting block set and $K_0=K\cap J_0$. If $K_0<J_0$, some oriented ordered coloring of cost at most $810n$ has different orbits under $K_0$ and $J_0$.

**Proof.**

1. **Small primitive actions.** The induced action of the setwise stabilizer of each block on it is primitive. Any smaller nontrivial block for that action would also be a block for $J$. Call a block large if $b\ge33$ and the induced action contains $A_b$. On every other block mark all points for $b\le32$, or a base of size at most $\max(\sqrt b,25)$ by the primitive base bound in [HLM](../references.md#references::ref::HLM). A base has trivial pointwise stabilizer. Use the simultaneous list coloring of [coloring](#5_auxiliary/3_representations::def::coloring), with zero on large blocks.

   Let $J_1$ be the pointwise stabilizer of all nonlarge blocks in $J_0$, and $K_1=K_0\cap J_1$. The coloring stabilizer in $J_0$ lies in $J_1$.

   For any $B\le A$ the orbits of $x$ agree precisely when $A=B A_x$, by matching images and taking inverses. Thus the coloring suffices unless $J_0=K_0J_1$. In that case $K_1<J_1$. It is enough to refine by a coloring separating these last groups. If the refined stabilizer $S\le J_1$ gave $J_0=K_0S$, intersection would give $J_1=K_1S$.

2. **Projections on one large block.** The group $J_1$ is normal in $J$ by invariance of the block types. Its projection on each large block is trivial or contains $A_b$, by simplicity and the trivial centralizer of $A_b$ in $S_b$. Drop trivial projections. Suppose on some block the corresponding projection $L$ of $K_1$ satisfies $A_b\nleq L$.

   If $L$ is intransitive, mark a point. If it is transitive imprimitive, mark a pair within a part of a proper nontrivial block system. The larger projection is transitive on points and pairs, whereas the pair cannot move across parts under $L$. For primitive $L$ mark a base by [HLM](../references.md#references::ref::HLM). Its ordinary coloring orbit under $L$ has size $|L|$. If the two orbits agree, the larger stabilizer is nontrivial. Refine by marking a point it moves. The larger orbit grows and the smaller one still has size $|L|$.

   Extend these tests by zero off the chosen block before orienting. Different ordinary orbits stay different after including orientations. The extra cost is at most $401n$.

3. **Signs and diagonal links.** Both groups now project onto at least $A_b$ on each retained block. If their images under the tuple of signs differ, take a linear functional on the sign space over $\mathbb F_2$ vanishing on the smaller image but nonzero on the larger. Mark and orient the union of the blocks in its support. This class cannot be reversed by $K_1$ and can be reversed by $J_1$.

   With equal sign images the smaller sign kernel is proper in the larger. Each projects onto every alternating factor, since commutators already do so. By [diagonals](../1_groups/2_sections.md#1_groups/2_sections::lem::diagonals) each is a product of diagonals. Every link in the larger kernel persists in the smaller, and equality of the partitions would force equality of orders. Choose two coordinates linked only in the smaller kernel. They have equal size by the alternating orders. The linking isomorphism $\varphi$ is induced by a bijection of letters by [outer](../1_groups/2_sections.md#1_groups/2_sections::lem::outer).

   To see why a new link must occur, each diagonal factor of the smaller kernel projects onto every coordinate it meets, so it must respect every identification already imposed in the larger kernel. Its partition is obtained by joining parts of the larger partition. If there were no joining, both kernels would have the same order, contradicting proper inclusion. The two coordinates of a new link belong to different parts of the larger partition and can therefore be moved independently there.

   Mark the supports of a three-cycle $w$ on the first block and of $\varphi(w)$ on the second, using the same binary color. The sign kernel is normal in $K_1$, so conjugations on its two coordinates intertwine via $\varphi$. Preserving the first support sends $w$ to $w$ or $w^{-1}$, forcing preservation of the second support. The larger sign kernel can fix the first block and move the second support. This separates the orbits at cost at most $n$. In each case the total cost after refinement is at most $810n$. $\blacksquare$

---

<a id="5_auxiliary/3_representations::thm::universal"></a>`thm::universal` << [def::coloring](#5_auxiliary/3_representations::def::coloring)

**Theorem (A domain detecting orbit partitions).**

For $s\ge1$ there is an explicit $S_s$-set $\mathcal U_s$ of size $2^{O(s)}$ on which distinct subgroups have distinct orbit partitions. The list and the action of any specified permutation can be constructed deterministically in $2^{O(s)}$ bit operations.

**Proof.**

1. **Induction on the letters.** For $K<J\le S_n$ we separate their orbits on some coloring of cost at most $2000n$. Degree one is vacuous. In the notation of [bottom](#5_auxiliary/3_representations::lem::bottom) let $\pi$ be the action on the $k$ blocks. Here $1\le k\le n/2$.

   A coloring on the $k$ blocks lifts to the original letters by choosing one representative of each block, transferring the classes and their orientations to the representatives, and making the remaining points a new oriented class. This adds at most $\log\binom nk\le n$ to the cost. The stabilizer of the lift projects into the stabilizer of the original coloring.

   If $\pi(K)<\pi(J)$, lift a separating coloring supplied by induction. Otherwise $K_0<J_0$. Take a coloring $x$ from [bottom](#5_auxiliary/3_representations::lem::bottom). Unless it already works, the orbit and index formulas give
   $$
        [J_x:K_x]=[J:K]=[J_0:K_0]>
                    [(J_0)_x:(K_0)_x].
   $$
   For the strict inequality use $|x^{K_0}|<|x^{J_0}|$ from the bottom coloring. The equality of the two full orbits, which we assumed in this case, gives the left equality by orbit-stabilizer. Moreover

   $$
         [J_x:K_x]=[\pi(J_x):\pi(K_x)]
                       [(J_0)_x:(K_0)_x].
   $$

   Hence $\pi(K_x)<\pi(J_x)$. Lift the inductive coloring for these two images and refine $x$ by the lift. The refined stabilizer $S$ preserves both colorings. If $J=KS$, then $S\le J_x$ gives $J_x=K_xS$. Projecting would force the two top orbits to agree. This contradiction proves separation. The cost is at most $810n+n+2000k\le2000n$.

2. **Construction.** Use all colorings of cost at most $2000s$. If two subgroups have the same orbit partition, the subgroup they generate has the same partition. Strict inclusion is excluded by the first step. Enumerate the at most $2^{s-1}$ compositions of $s$, keeping those with multinomial coefficient at most $2^{2000s}$.

   This integer test uses polynomially many bits. List classes successively by subsets, then orientations by at most $s$ bits. Every partial choice extends to a full coloring, so the time and size are $2^{O(s)}$. Transport orientations by comparing the transported orders with the sorted orders by parity. The construction needs no base search. $\blacksquare$

---

## Label vectors

<a id="5_auxiliary/3_representations::cor::labels"></a>`cor::labels` << [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation), [2_algebra/1_fields::def::field_data](../2_algebra/1_fields.md#2_algebra/1_fields::def::field_data)

**Corollary (Distinct equivariant lines).**

For $G\le S_s$, $s\ge1$, acting explicitly on a nonempty set $\Lambda$ with $q$ orbits, over every given finite field there is a permutation module of dimension
$$
                  |\mathcal U_s|^2+\lceil\log q\rceil
$$
with nonzero binary vectors $t_\lambda$ on pairwise distinct lines satisfying $t_\lambda^g=t_{\lambda^g}$. The module extends to $S_s$ and depends only on $s$ and the number of extra fixed coordinates. The construction costs $2^{O(s)}U^{O(1)}$ including the action data.

**Proof.**

1. **A stabilizer as a vector.** Use [universal](#5_auxiliary/3_representations::thm::universal) with coordinates $(u,v)\in\mathcal U_s^2$, moving only the second index. In each label orbit choose $\lambda_0$, put $K=G_{\lambda_0}$ and set
   $$
                t_{\lambda_0}(u,v)=[v\in u^K].
   $$
   For an element $g$ to fix this vector it must preserve the support of each row indexed by $u$. This support is the whole orbit $u^K$. Thus $\langle K,g\rangle$ has exactly the same orbits as $K$ on $\mathcal U_s$, and [universal](#5_auxiliary/3_representations::thm::universal) implies $g\in K$. Conversely every member of $K$ fixes the vector. Moving only the second coordinate is essential. Acting on both coordinates would allow permutations of the orbits as a family.

2. **All labels.** Transport this vector to the entire orbit and append fixed binary digits identifying the orbit. The stabilizer equality gives well-defined vectors. Each representative has ones on its diagonal, so all translates are nonzero. Two nonzero binary vectors are proportional only if equal. Orbit searches on the labels yield representatives and stabilizer generators by [sift](../1_groups/1_presentations.md#1_groups/1_presentations::lem::sift). Orbit searches for each such stabilizer on $\mathcal U_s$ fill the entries. These operations cost polynomial time in the explicit input and the constructed domain size. $\blacksquare$
