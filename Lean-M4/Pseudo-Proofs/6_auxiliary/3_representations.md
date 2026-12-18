---
namespace: 6_auxiliary/3_representations
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../3_algebra/1_fields.md
---

# A common permutation module for labels

A label orbit for a group on $s$ letters can contain as many as $s!$ points. Its ordinary permutation module can therefore be too expensive to tensor with a second representation. We encode the labels by distinct lines in a space of dimension singly exponential in $s$. The space works for every subgroup and every transitive label set at once.

## Objects that separate subgroups

<a id="6_auxiliary/3_representations::def::coloring"></a>`def::coloring`

**Definition (Oriented ordered coloring).**

On $n$ points take an ordered partition into nonempty classes. Give each class a linear order up to even permutation. For class sizes $n_1,\ldots,n_t$ define the cost
$$
             c=\log\frac{n!}{\prod_i n_i!}.
$$
The stabilizer preserves each class and acts evenly on it. Any two colorings have a common refinement by the nonempty intersections in lexicographic order, oriented arbitrarily. Its stabilizer lies in both stabilizers, since signs multiply on disjoint invariant sets. Its cost is at most the sum of the two costs. For fixed intersection sizes, forgetting the orientations and taking both coarsenings gives an injection into pairs of ordinary ordered colorings of the original sizes.

On disjoint blocks of sizes $b$ we may mark lists of $r\le\min(b,\sqrt b+25)$ points by the colors $1,\ldots,r$, reusing the indices between blocks. Give unmarked points color zero. The contribution of a block to the sum of one plus the color index over all points is $b+r(r+1)/2\le400b$. This still holds for $r=b\le32$. Encoding color $j$ by $j$ ones and a zero shows that the cost is at most $400n$. Every assignment with the same histogram uses the same number of bits and can be recovered in point order.

   The inequality used in this count follows from $r^2\le(\sqrt b+25)^2$ and $r\le b$ for $b\ge1$. The coloring is simultaneous. In different blocks we reuse the colors because the subgroup being tested preserves each block individually. The orientation of a class supplies a parity constraint at no additional multinomial cost. Its two possible values will be counted separately in the final enumeration.

---

<a id="6_auxiliary/3_representations::lem::witness_pairs"></a>`lem::witness_pairs`

**Lemma (A small set of distinguishing points).**
Let $S$ have $m>2^{96}$ points and write $h=1+\lfloor\log m\rfloor$. Suppose each ordered pair $u\ne v$ has a family of $3h^3$ witness pairs $(x,y)$ in $S^2$ with distinct first coordinates and distinct second coordinates within its family. There is a set $B$ with $h|B|\le2m$ containing both coordinates of at least one witness for every $u\ne v$.

**Proof.**
Assign each point two independent uniform colors in $\{1,\ldots,h\}$, independently between points. For a fixed pair and a fixed color $i$, the events that the first color of $x$ and the second color of $y$ are both $i$ use disjoint random variables across its witnesses. This remains true for diagonal pairs. The probability of missing the color is at most
$$
       (1-h^{-2})^{3h^3}\le e^{-3h}<2^{-3h}.
$$
There are fewer than $m^2 h<2^{3h}$ events. Thus some coloring works for every pair and color. Take the union of the two classes of a common color of smallest total size. Averaging gives the size bound. Only existence is used.

The numerical threshold also gives $513(3h^3)^4\le m$. At $h=97$ compare with $2^{96}$ directly. The ratio $(1+1/h)^{12}$ is less than two thereafter, whereas $2^{h-1}$ doubles. $\blacksquare$

---

<a id="6_auxiliary/3_representations::lem::orbital"></a>`lem::orbital`

**Lemma (The case of several orbits on ordered pairs).**
If a primitive group $Q$ of degree $m>2^{96}$ is not doubly transitive, there is a base of size at most $2m/(1+\lfloor\log m\rfloor)$.

**Proof.**
Color ordered pairs by their $Q$-orbit. Let $\Delta(u,v)$ count points $w$ at which $(w,u)$ and $(w,v)$ have different colors. This Hamming distance is positive for $u\ne v$ by the diagonal color, is invariant under $Q$ and satisfies the triangle inequality. Fix an off-diagonal orbit of outdegree $r$, with distance $e$ on each arc. Its underlying undirected graph is connected by primitivity.

For any $w$, each orbit of $Q_w$ other than $\{w\}$ has an incident arc going outside it by connectedness. By transitivity within that orbit each of its points is incident to such an arc. The arc crosses two different colors in row $w$. Thus at least $(m-1)/2$ arcs cross colors in each row. Summing over rows and the $mr$ arcs gives $m-1\le2re$.

The diameter in $\Delta$ is at most $16e^2$. Otherwise on a graph path from a point to one at distance greater than $16e^2$ take the first points reaching distances $4ei$ for $0\le i\le4e$. Each distance overshoots by at most $e$, so the selected points have pairwise distance at least $3e$. Their outgoing neighborhoods are disjoint. This gives $(4e+1)r\le m$, contradicting $m-1\le2re$.

Choose an off-diagonal orbit of minimum valency $r_0\le m/2$, possible because there are at least two off-diagonal orbits. The minimizing orbit may be the original one. For any fixed $u$ and row $w$, at least $r_0$ entries differ from the color at $u$, using that orbit or its complement. Summing over rows yields $m r_0\le\sum_v\Delta(u,v)\le16m e^2$. Apply the crossing bound to this minimizing orbit to get
$$
                    m-1\le2r_0(16e^2)\le512e^4 .
$$
The original orbit was arbitrary. Thus every ordered pair of distinct points has at least $3h^3$ distinguishing rows by [witness_pairs](#6_auxiliary/3_representations::lem::witness_pairs). Use diagonal witnesses $(w,w)$ in that lemma. An element fixing all selected rows fixes every point because the selected column signatures are distinct. $\blacksquare$

---

<a id="6_auxiliary/3_representations::lem::remaining"></a>`lem::remaining`

**Lemma (Reducing a doubly transitive block).**
Suppose $Q$ acts doubly transitively on a block of size $b\ge33$ and misses $A_b$. Some subset $S$ of size $m\ge2$ has faithful setwise stabilizer on $S$. With $h=1+\lfloor\log m\rfloor$, at most $97m/h$ marked points of $S$ suffice to kill this stabilizer.

**Proof.**
Choose an inclusion-minimal $S$ with $|S|\ge2$ such that every permutation of the block agrees off $S$ with an element of $Q$, and the pointwise stabilizer of the complement induces a doubly transitive group $R$ on $S$. The whole block qualifies. For $m>2$, $R$ cannot be triply transitive. Otherwise delete one point. Its stabilizer is still doubly transitive on the remainder. To realize a prescribed permutation on the enlarged complement, first match it on the old complement and precede that element by one supported in $S$ taking the deleted point to the required preimage.

An element $g\in Q$ fixing $S$ pointwise has support in the complement. Its conjugate by any permutation belongs to $Q$, since the conjugating permutation can be replaced by one agreeing there. If $g$ moves $x$, conjugate by the transposition of $x$ with a point of $S$ and multiply by $g^{-1}$. This produces a three-cycle, contradicting the primitive three-cycle argument of [double](../2_groups/2_sections.md#2_groups/2_sections::lem::double). Hence restriction is faithful. For $m\le2^{96}$ mark all of $S$.

For larger $m$, choose an $R$-orbit of distinct ordered triples whose number $r$ of completions of each ordered pair is at most $m/2$. Such an orbit exists because there are at least two and the completion counts sum to $m-2$. Mark a representative triple. Every member of the setwise stabilizer fixing that triple preserves its orbit, since this stabilizer normalizes $R$.

For distinct $u,v$ let $(x,y)$ witness that $(x,y,u)$ belongs to this orbit and $(x,y,v)$ does not. There are $r(m-r)$ witnesses. Indeed $(m-1)r$ pairs admit $u$ by transitivity and counting triples, and each then misses $m-r$ possible points $v$. Double transitivity makes the count uniform over the $m-1$ choices of $v$.

Each first or second coordinate appears at most $r$ times because each ordered pair of distinct points has $r$ completions in any two specified slots. Greedily selecting a witness and removing all with its first or its second coordinate therefore gives at least $(m-r)/2\ge m/4$ witnesses with separate first and second coordinates. This exceeds $3h^3$ by the numerical estimate in [witness_pairs](#6_auxiliary/3_representations::lem::witness_pairs).

Mark the small set supplied there as well. Any member of the setwise stabilizer fixing all marks preserves the triple relation and cannot move $u$ to a different $v$ by the selected witness. The total number of marks is at most $3+2m/h\le97m/h$. $\blacksquare$

---

<a id="6_auxiliary/3_representations::lem::marks"></a>`lem::marks` << [def::coloring](#6_auxiliary/3_representations::def::coloring)

**Lemma (A sufficient coloring certificate).**
Suppose disjoint blocks are preserved individually. On each block of size $b$ let $Q$ be a primitive group missing $A_b$, or any group for $b\le32$. There is an ordinary simultaneous coloring of cost at most $293n$ whose stabilizer in each of these actions is trivial. Points outside these blocks may receive the default color. Orienting the classes afterwards preserves the conclusion.

**Proof.**
For $m\ge1$ write $h(m)=1+\lfloor\log m\rfloor$. It suffices to exhibit a nonempty subset $S$ of size $m$ in each block and $q$ numbered marks in $S$ such that
$$
  qh(m)\le97m,\qquad
  \{g\in Q:S^g=S,\ \text{each mark is fixed by }g\}=1 .
$$
For $b\le2^{96}$ take the full block and mark every point. For larger blocks in the non-doubly-transitive case take the full block and the base from [orbital](#6_auxiliary/3_representations::lem::orbital). In the doubly transitive case use [remaining](#6_auxiliary/3_representations::lem::remaining). These choices only prove existence. The enumeration below does not search for a minimum base.

Encode membership in $S$ and the presence of a mark by two bits at each point, using two zero bits outside the blocks. For mark $j$ append $h(j)$ ones, a zero and its binary digits, at most $3h(j)$ more bits. Reuse the indices in different blocks. Every coloring with the same histogram has the same encoded length, at most $2n+\sum 3q h(m)\le293n$, and decoding in point order is unique. The logarithm of the multinomial count is therefore at most $293n$. A block-preserving element preserving the coloring fixes each mark in its block, so the certificate gives the assertion. $\blacksquare$

---

<a id="6_auxiliary/3_representations::lem::bottom"></a>`lem::bottom` << [def::coloring](#6_auxiliary/3_representations::def::coloring)

**Lemma (Separation inside the blocks).**

Let $K<J\le S_n$. In each nonsingleton $J$-orbit take all translates of a smallest block of size at least two, allowing the whole orbit. Let $J_0$ be the kernel on the resulting block set and $K_0=K\cap J_0$. If $K_0<J_0$, some oriented ordered coloring of cost at most $810n$ has different orbits under $K_0$ and $J_0$.

**Proof.**

1. **Small primitive actions.** The induced action of the setwise stabilizer of each block on it is primitive. Any smaller nontrivial block for that action would also be a block for $J$. Call a block large if $b\ge33$ and the induced action contains $A_b$. For all remaining blocks use [marks](#6_auxiliary/3_representations::lem::marks) simultaneously, leaving the large blocks unmarked. The ordinary classes already have trivial stabilizer inside each of the smaller projections.

   Let $J_1$ be the pointwise stabilizer of all nonlarge blocks in $J_0$, and $K_1=K_0\cap J_1$. The coloring stabilizer in $J_0$ lies in $J_1$.

   For any $B\le A$ the orbits of $x$ agree precisely when $A=B A_x$, by matching images and taking inverses. Thus the coloring suffices unless $J_0=K_0J_1$. In that case $K_1<J_1$. It is enough to refine by a coloring separating these last groups. If the refined stabilizer $S\le J_1$ gave $J_0=K_0S$, intersection would give $J_1=K_1S$.

2. **Projections on one large block.** The group $J_1$ is normal in $J$ by invariance of the block types. Its projection on each large block is trivial or contains $A_b$, by simplicity and the trivial centralizer of $A_b$ in $S_b$. Drop trivial projections. Suppose on some block the corresponding projection $L$ of $K_1$ satisfies $A_b\nleq L$.

   If $L$ is intransitive, mark a point. If it is transitive imprimitive, mark a pair within a part of a proper nontrivial block system. The larger projection is transitive on points and pairs, whereas the pair cannot move across parts under $L$. For primitive $L$ missing $A_b$ use [marks](#6_auxiliary/3_representations::lem::marks). Its ordinary coloring orbit under $L$ has size $|L|$. If the two orbits agree, the larger stabilizer is nontrivial. Refine by marking a point it moves. The larger orbit grows and the smaller one still has size $|L|$.

   Extend these tests by zero off the chosen block before orienting. Different ordinary orbits stay different after including orientations. The extra cost is at most $401n$.

3. **Signs and diagonal links.** Both groups now project onto at least $A_b$ on each retained block. If their images under the tuple of signs differ, take a linear functional on the sign space over $\mathbb F_2$ vanishing on the smaller image but nonzero on the larger. Mark and orient the union of the blocks in its support. This class cannot be reversed by $K_1$ and can be reversed by $J_1$.

   With equal sign images the smaller sign kernel is proper in the larger. Each projects onto every alternating factor, since commutators already do so. By [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals) each is a product of diagonals. Every link in the larger kernel persists in the smaller, and equality of the partitions would force equality of orders. Choose two coordinates linked only in the smaller kernel. They have equal size by the alternating orders. The linking isomorphism $\varphi$ is induced by a bijection of letters by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer).

   To see why a new link must occur, each diagonal factor of the smaller kernel projects onto every coordinate it meets, so it must respect every identification already imposed in the larger kernel. Its partition is obtained by joining parts of the larger partition. If there were no joining, both kernels would have the same order, contradicting proper inclusion. The two coordinates of a new link belong to different parts of the larger partition and can therefore be moved independently there.

   Mark the supports of a three-cycle $w$ on the first block and of $\varphi(w)$ on the second, using the same binary color. The sign kernel is normal in $K_1$, so conjugations on its two coordinates intertwine via $\varphi$. Preserving the first support sends $w$ to $w$ or $w^{-1}$, forcing preservation of the second support. The larger sign kernel can fix the first block and move the second support. This separates the orbits at cost at most $n$. In each case the total cost after refinement is at most $810n$. $\blacksquare$

---

<a id="6_auxiliary/3_representations::thm::universal"></a>`thm::universal` << [def::coloring](#6_auxiliary/3_representations::def::coloring)

**Theorem (A domain detecting orbit partitions).**

For $s\ge1$ there is an explicit $S_s$-set $\mathcal U_s$ of size $2^{O(s)}$ on which distinct subgroups have distinct orbit partitions. The list and the action of any specified permutation can be constructed deterministically in $2^{O(s)}$ bit operations.

**Proof.**

1. **Induction on the letters.** For $K<J\le S_n$ we separate their orbits on some coloring of cost at most $2000n$. Degree one is vacuous. In the notation of [bottom](#6_auxiliary/3_representations::lem::bottom) let $\pi$ be the action on the $k$ blocks. Here $1\le k\le n/2$.

   A coloring on the $k$ blocks lifts to the original letters by choosing one representative of each block, transferring the classes and their orientations to the representatives, and making the remaining points a new oriented class. This adds at most $\log\binom nk\le n$ to the cost. The stabilizer of the lift projects into the stabilizer of the original coloring.

   If $\pi(K)<\pi(J)$, lift a separating coloring supplied by induction. Otherwise $K_0<J_0$. Take a coloring $x$ from [bottom](#6_auxiliary/3_representations::lem::bottom). Unless it already works, the orbit and index formulas give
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

   This integer test uses polynomially many bits. List classes successively by subsets, then orientations by at most $s$ bits. Every partial choice extends to a full coloring, so the time and size are $2^{O(s)}$. Transport orientations by comparing the transported orders with the sorted orders by parity. The construction needs no base search.

3. **An equivalent choice of test domain.** One can instead use binary words as colors. For each assignment $w$ with $\sum_x |w(x)|\le 2000s$, include one copy of the orbit of its oriented coloring. Start with the increasing order in each class. The stabilizer is the group preserving the words and acting evenly on every class. This also describes the orbit as a coset space, with its own copy for each $w$.

   To see why these tests suffice, reorder the classes of any separating coloring so that $n_1\ge\cdots\ge n_t$. Give class $i$ the binary expansion of $i$ with its leading one deleted. The first word is empty. Write $h_j=|\{i:n_i\ge j\}|$. The array with $n_i$ boxes in row $i$ has $h_j$ boxes in column $j$. Fill each row with its index and independently permute the entries within each column. The entries in a column are distinct, and each resulting filling is a word with the original multiplicities when read in fixed box order. Hence
   $$
      \prod_{i=1}^t i^{n_i}=\prod_{j=1}^{n_1}h_j!
            \le \frac{s!}{\prod_i n_i!},
      \qquad
      \sum_i n_i\lfloor\log i\rfloor\le c.
   $$
   The words therefore fit the budget. Renaming the classes changes no stabilizer. If the separating point uses other orientations, the stabilizer is still the same, since parity on a class is independent of its chosen order. The two subgroup orbits agree at a point precisely when each element of the larger subgroup acts there like some element of the smaller one. Thus the new test retains separation.

   For counting, encode each word bit by a continuation bit followed by its value, then end each word by a stop bit. After $s$ words pad the record to $4001s$ bits. The prescribed number of words makes the encoding injective. There are at most $2^{4001s}$ assignments, and each orbit has at most $2^{4001s}$ possible assignments with at most $2^s$ choices of orientations.

   The disjoint union consequently has size at most $2^{8003s}$. Enumerate the records and reject invalid ones. For each valid assignment traverse its orbit using adjacent transpositions, storing the transported parities together with the assignment. This gives the same time bound and never requires a list of $S_s$. $\blacksquare$

---

## Label vectors

<a id="6_auxiliary/3_representations::cor::labels"></a>`cor::labels` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Corollary (Distinct equivariant lines).**

For $G\le S_s$, $s\ge1$, acting explicitly on a nonempty set $\Lambda$ with $q$ orbits, over every given finite field there is a permutation module of dimension
$$
                  |\mathcal U_s|^2+\lceil\log q\rceil
$$
with nonzero binary vectors $t_\lambda$ on pairwise distinct lines satisfying $t_\lambda^g=t_{\lambda^g}$. The module extends to $S_s$ and depends only on $s$ and the number of extra fixed coordinates. The construction costs $2^{O(s)}U^{O(1)}$ including the action data.

**Proof.**

1. **A stabilizer as a vector.** Use [universal](#6_auxiliary/3_representations::thm::universal) with coordinates $(u,v)\in\mathcal U_s^2$, moving only the second index. In each label orbit choose $\lambda_0$, put $K=G_{\lambda_0}$ and set
   $$
                t_{\lambda_0}(u,v)=[v\in u^K].
   $$
   For an element $g$ to fix this vector it must preserve the support of each row indexed by $u$. This support is the whole orbit $u^K$. Thus $\langle K,g\rangle$ has exactly the same orbits as $K$ on $\mathcal U_s$, and [universal](#6_auxiliary/3_representations::thm::universal) implies $g\in K$. Conversely every member of $K$ fixes the vector. Moving only the second coordinate is essential. Acting on both coordinates would allow permutations of the orbits as a family.

2. **All labels.** Transport this vector to the entire orbit and append fixed binary digits identifying the orbit. The stabilizer equality gives well-defined vectors. Each representative has ones on its diagonal, so all translates are nonzero. Two nonzero binary vectors are proportional only if equal. Orbit searches on the labels yield representatives and stabilizer generators by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). Orbit searches for each such stabilizer on $\mathcal U_s$ fill the entries. These operations cost polynomial time in the explicit input and the constructed domain size. $\blacksquare$
