---
namespace: 2_groups/2_sections
imports:
  - ../1_model/1_target.md
  - 1_presentations.md
---

# Simple sections and short point stabilizers

Products of simple groups arise in two roles. Their normal subgroups and diagonal identifications control correlations between coordinates. Their point stabilizers give tests supported on short lists of points.

## Products of simple groups

<a id="2_groups/2_sections::lem::normal_images"></a>`lem::normal_images`

**Lemma (Perfect images survive intersections).**
Let $\psi:J\to T$ be onto a perfect group. If each of a finite collection of normal subgroups of $J$ maps onto $T$, so does their intersection. Consequently any surjection from a subgroup of a direct product onto a nonabelian simple group factors through one coordinate projection.

**Proof.**

For two normal subgroups their commutator is contained in the intersection and maps onto $[T,T]=T$. Repeat, with the empty intersection interpreted as $J$. In a subgroup of a direct product the projection kernels have trivial intersection. Their images in a simple quotient are either trivial or the whole quotient. At least one must be trivial, giving the asserted factorization. $\blacksquare$

---

<a id="2_groups/2_sections::lem::diagonals"></a>`lem::diagonals`

**Lemma (Subdirect products).**
A subgroup projecting onto each of a finite list of nonabelian simple groups is a direct product of diagonals. In a diagonal, the coordinate copies are identified by isomorphisms. If $D\le T^r$ for a nonabelian simple $T$, then the action on the coordinates with full projection splits off as a direct factor of $D$ from the remaining coordinates. For subgroups of a product of nonabelian simple groups and an abelian group, the full simple projections together split off from the abelian projection when all simple projections are full.

**Proof.**

1. **Full projections.** Add one full coordinate at a time. The kernel of projection to the preceding coordinates is normal in the new simple coordinate, hence is either full or trivial. In the latter case the new coordinate is a surjective image of the preceding product. Exactly one independent simple factor maps onto it, by [normal_images](#2_groups/2_sections::lem::normal_images) and simplicity. This proves the diagonal description.

2. **Two factors.** For a subgroup of $A\times B$ projecting onto both factors, the subgroups

   $$
    A_0=\{a:(a,1)\in D\},\qquad B_0=\{b:(1,b)\in D\}
   $$

   are normal and $A/A_0$ and $B/B_0$ are isomorphic by following pairs. A nontrivial quotient of the full simple projection has a simple factor of its displayed types because every normal subgroup of a direct product of nonabelian simple groups is a subproduct. Indeed, taking commutators with a coordinate where the normal subgroup projects nontrivially puts that full coordinate in the subgroup.

3. **Equal types.** In the equal-type case let $A$ be the projection on the full coordinates and $B$ the projection on all remaining ones. Each coordinate of $B$ has order strictly below $|T|$. Successively projecting onto one coordinate and taking its kernel gives a series in $B$ whose links embed in those proper coordinate groups. No link can have $T$ as a composition factor. But any nontrivial quotient of $A$, a product of copies of $T$, would have such a factor. Hence the common quotient in step 2 is trivial, giving $D=A\times B$. For an abelian remaining projection the same argument uses the absence of nonabelian factors. $\blacksquare$

---

<a id="2_groups/2_sections::lem::transitive_product"></a>`lem::transitive_product`

**Lemma (Point stabilizers in a product).**
Let $M=T^r$ act faithfully and transitively on $b$ points, with $T$ nonabelian simple. Put $\mu(T)=\min_{J<T}[T:J]$. For a point $x$ the full coordinate projections of $M_x$ are in diagonal blocks of width at least two. One has
$$
                    2^r\le b,\qquad \mu(T)^{r/2}\le b .
$$
If a transitive overgroup normalizes $M$ and permutes its factors transitively, the projections of $M_x$ are either all proper or all full.

**Proof.**

A direct factor inside $M_x$ would be a nontrivial normal subgroup of $M$ fixing every point. Therefore [diagonals](#2_groups/2_sections::lem::diagonals) excludes singletons among the full projections. Each proper projection costs at least $\mu(T)\ge 2$ in the index. Each diagonal of width $w\ge2$ costs $|T|^{w-1}\ge\max(2^w,\mu(T)^{w/2})$. Multiply these estimates. The overgroup equals the product of its point stabilizer and $M$, by transitivity of $M$. Since $M$ fixes the factor indices, the point stabilizer still permutes the factors transitively. $\blacksquare$

---

## Automorphisms and short point tests

<a id="2_groups/2_sections::lem::outer"></a>`lem::outer` << [1_model/1_target::as::classification](../1_model/1_target.md#1_model/1_target::as::classification)

**Lemma (Outer automorphisms).**
The outer automorphism group of a nonabelian finite simple group has derived length at most four. For $t\ge7$ the automorphisms of $A_t$ are exactly those induced by permutations of its natural letters.

**Proof.**

1. **Outer actions.** Use [classification](../1_model/1_target.md#1_model/1_target::as::classification) for the family split. For the numerical bound we invoke the outer automorphism results below in their usual finite simple group formulation. They include the Tits group and the small isomorphisms. The covering statement by itself specifies no outer automorphisms. For alternating and Lie-type simple groups [BT](../references.md#references::ref::BT) records derived length at most three for the outer group. For each sporadic group and the Tits group its order is at most two by [Atlas](../references.md#references::ref::Atlas). Hence four derived steps always suffice. The stronger statement about natural letters will be proved directly.

2. **Recognizing three-cycles.** For the natural-letter assertion, among elements of order three the three-cycles have strictly largest centralizer. Indeed the order in $A_t$ for $j$ disjoint three-cycles is $3^j j!(t-3j)!/2$. There is an odd element in the symmetric centralizer by swapping unused letters for $j=1$ or two cycles otherwise. For $j=2$ use $(t-3)(t-4)(t-5)>6$. For $j\ge3$ use

   $$
                    (t-3)!/(t-3j)!\ \ge\ (3j-3)!\ >\ 3^{j-1}j!,
   $$

   where the last inequality follows at $j=3$ and then by induction.

3. **Recovering letters.** Thus the cyclic groups of the three-cycles recover the three-element subsets. Two distinct such groups commute if their supports are disjoint. If their intersection of supports has size two they generate $A_4$ on the union, and if it has size one they generate $A_5$ there.

   For the first claim conjugate a cycle using the other cycle to obtain the cycles on the other triples. For the second, conjugating a cycle by the other gives two triples meeting in two points, yielding $A_4$. Using one additional triple through the remaining point and its translates gives all three-cycles. Hence automorphisms preserve the adjacency relation of meeting in two points.

   The largest families of mutually adjacent triples are exactly the triples through a fixed pair. To see this start with two adjacent triples. Any further triple either contains their common pair or lies in their four-element union. In the latter case, if it omits a member of the pair, the whole family is confined to that union. There are at most four such triples, fewer than $t-2$. This recovers the pairs, whose adjacency is read by intersection of their triple families. In the same way the largest families of pairwise intersecting pairs are the stars at individual letters, larger than a triangle.

   A permutation on the letters is therefore induced on all triples. After removing that permutation an automorphism fixes every triple subgroup. For each $g\in A_t$, conjugation by $g$ and by its new image then have identical actions on triples. The action on triples is faithful, as the recovery of letters shows. This proves the assertion. $\blacksquare$

---

<a id="2_groups/2_sections::thm::short_points"></a>`thm::short_points`

**Theorem (Point tests for a simple quotient).**
Let $Y\le S_b$ and let $f:Y\to T$ be onto a nonabelian simple group. There is a nonempty set of at most $1+\lfloor\log b\rfloor$ points whose pointwise stabilizer has proper image in $T$. This bound is independent of the orders of all the composition factors.

**Proof.**

1. **Reduction to a primitive action.** In an intransitive action choose one orbit projection through which $f$ factors by [normal_images](#2_groups/2_sections::lem::normal_images). For a transitive imprimitive group let $J$ be the kernel on a nontrivial block system. If $f(J)=1$, use the induced group on the blocks and lift a chosen set by taking one point per block.

   If $f(J)=T$, the map on $J$ factors through the action on one block $B$. Let $D$ denote the pointwise stabilizer of $B$ in $Y$. We have $D\cap J\le\ker f$ by this factorization.

   Both $D$ and $J$ are normal in the setwise stabilizer $Y_B$, so $[D,J]\le D\cap J$. Applying $f$ shows that $f(D)$ centralizes $f(J)=T$, and $Z(T)=1$.

   Since $J\le Y_B$, the restriction to $Y_B$ is onto $T$ and factors through its action on $B$. A permutation fixing one point in $B$ must preserve the block containing it. Thus a **nonempty** point test inside $B$ also works in $Y$. Each reduction strictly decreases the degree without increasing the number of selected points. The process must reach a primitive action since degree one cannot have a nontrivial quotient.

2. **A primitive action.** Choose a minimal nontrivial normal subgroup $M$ of $Y$. It is transitive since its orbits form an invariant partition. If $M$ is elementary abelian, it is regular, because stabilizers of an abelian transitive group are trivial in a faithful action. A point $x$ together with $x^{m_i}$ for a generating set of size at most $\log b$ of $M$ is a base. An element fixing them conjugates each $m_i$ to itself by regularity, hence fixes all points.

   Otherwise $M=S^r$ for $S$ nonabelian simple. If $f(M)=T$, precisely one factor survives and the factors are permuted transitively by minimality. Thus $r=1$ and $f|_M$ is an isomorphism. For nontrivial $M_x$, the group $f(Y_x)$ normalizes the nontrivial proper subgroup $f(M_x)$, and is therefore proper. For regular $M$ take $x$ and $x^m$ for any $m\ne1$. Their stabilizer centralizes $m$ and has proper image.

   Suppose $f(M)=1$. The group $C=C_Y(M)$ is semiregular, since any of its elements fixing $x$ fixes the orbit $x^M$. If $f(C)=T$, choose $c\in C$ with $f(c)\ne1$. An element fixing $x$ and $x^c$ centralizes $c$ by semiregularity and normality of $C$. Its image lies in a proper centralizer. This settles that case.

3. **Tests for the factor positions.** In the remaining case $f$ kills $MC$. The kernel of the permutation on the $r$ factors, modulo $MC$, embeds in $\operatorname{Out}(S)^r$. Its image in $T$ is solvable by [outer](#2_groups/2_sections::lem::outer) and normal, hence trivial. Thus $f$ factors through the action on the $r$ indices.

   Indeed, conjugation on $M$ has kernel $C$. In the kernel of the factor permutation it takes values in $\operatorname{Aut}(S)^r$. An element inducing an inner automorphism in every coordinate differs from a member of $M$ by an element of $C$. This identifies exactly the kernel $MC$ after passing to outer automorphisms. Its quotient is solvable regardless of the number of factors.

   For each $i$ choose a nonidentity $g_i$ in the $i$-th factor $S_i$. If $M_x$ has proper projection there, choose $g_i$ outside that projection. Keep $x$ and all $y_i=x^{g_i}$. For $j\ne i$ the relation $y_i\in x^{S_j}$ would put $g_i g_j'^{-1}$ in $M_x$ for some $g_j'\in S_j$. This is impossible at a proper projection. At a full projection [transitive_product](#2_groups/2_sections::lem::transitive_product) and [diagonals](#2_groups/2_sections::lem::diagonals) imply it can occur only when $i,j$ are the two members of the same width-two diagonal.

   An element fixing $x$ and all $y_i$ can therefore permute indices only within disjoint pairs. Its group has abelian permutation image, so its image under $f$ is proper. The number of chosen points is at most $1+r\le1+\lfloor\log b\rfloor$ by [transitive_product](#2_groups/2_sections::lem::transitive_product). $\blacksquare$

---

## Bounds for primitive and completely reducible actions

<a id="2_groups/2_sections::lem::primitive"></a>`lem::primitive` << [2_groups/1_presentations::def::parameters](1_presentations.md#2_groups/1_presentations::def::parameters)

**Lemma (Orders and multiplicities).**
A primitive permutation group $P$ of degree $b\ge2$ has composition length at most $3\log b$. The product of the orders of its abelian composition factors is at most $b^4$. If $\eta(P)\le\eta$, then
$$
                 \log|P|\le 14\eta\log b,\qquad
                 \log|P|\le 100b+\eta.
$$
A general permutation group with this parameter has log order at most $14\eta(b-1)$ for $b\ge1$. A faithful completely reducible linear group with this parameter on a vector space of size $v$ has log order at most $14\eta\log v$.

**Proof.**

1. **Primitive actions.** Denote the composition length by $c(P)$ and the product of the orders of the abelian factors by $a(P)$. The length estimate of [GPVR](../references.md#references::ref::GPVR) and the primitive-group estimate of [GMP](../references.md#references::ref::GMP) give

   $$
     c(P)\le(8\log b-4)/3\le3\log b,\qquad
     a(P)\le 24^{-1/3}b^{1+\log_9(48\cdot24^{1/3})}\le b^4 .
   $$

   For the latter estimate choose any prime divisor $p$ of $b$, possible since $b\ge2$. The cited upper bound on the product over all $p$-solvable factors bounds $a(P)$ as well. Each nonabelian factor contributes at most $\eta$ to the logarithm of the order. Consequently

   $$
            \log|P|\le\log a(P)+c(P)\eta
                         \le(4+3\eta)\log b\le14\eta\log b .
   $$

   For the second bound, if $A_b$ is absent then $\log|P|\le2b$ by [Maroti](../references.md#references::ref::Maroti). If $A_b$ is present and $b\ge5$, it contributes one nonabelian factor and the index is at most two. Thus $\log|P|\le\eta+1$. For $b<5$ the factorial bound suffices.

2. **Orbits and blocks.** Induct on $b$, starting with the trivial group in degree one. In an intransitive action project onto one orbit of size $s$ and let the kernel act faithfully on its complement. This costs at most $14\eta((s-1)+(b-s-1))$ in log order. For $k$ blocks of size $s$ charge the block action and then the successive kernel projections supported on the blocks. The corresponding sum is bounded by $14\eta((k-1)+k(s-1))=14\eta(b-1)$. Every group charged is a section, so its parameter is at most $\eta$. In the primitive case use $\log b\le b-1$.

3. **Linear actions.** First let a linear group $L$ act irreducibly over the prime field on a nonzero space $V$. Adjoin all translations. A block containing zero is stable under $L$. Translating that block by the negative of any member gives another block containing zero and hence the same block. It is closed under differences, so it is a prime-field subspace. Irreducibility makes this affine action primitive. The translations introduce only abelian factors, and step 1 gives $\log|L|\le14\eta\log |V|$.

   For an irreducible module over a larger field, choose a nonzero simple prime-field submodule. Multiplication by each nonzero scalar carries it isomorphically onto another simple prime-field submodule. Their sum is a nonzero submodule over the larger field and is therefore everything. A sum of simple submodules is semisimple, by adjoining a summand only when its intersection with the previous sum is zero.

   Apply this to the original simple summands. On the resulting prime-field summands $V_i$ the images act irreducibly and their joint action is faithful. Adding the bounds gives $14\eta\sum_i\log |V_i|=14\eta\log v$. For the zero space the faithful group is trivial. $\blacksquare$

---

## Point tests without the outer automorphism bound

<a id="2_groups/2_sections::lem::double"></a>`lem::double`

**Lemma (A base for a doubly transitive group).**

Let $Y\le S_n$ be doubly transitive with $A_n\nleq Y$. Put $h=1+\lfloor\log n\rfloor$ and $k=2^{194}+(64h)^2$. A set of at most $12hk$ points has trivial pointwise stabilizer in $Y$.

**Proof.**

We use a stabilizer chain and the splitting argument of Babai and Pyber<sup>[Pyber](../references.md#references::ref::Pyber)</sup>. Only the exponential estimate for primitive groups missing the alternating group in [primitive](#2_groups/2_sections::lem::primitive) is needed below.

1. **Minimum support.** Choose a nonidentity $a$ of minimum support size $m$. Then $m\ge4$. In a primitive group a transposition or a three-cycle generates, with its conjugates, the symmetric or alternating group respectively. Indeed the translates of the support are connected by primitivity. Overlapping transpositions generate the symmetric group on the union, and overlapping triples generate the alternating group on the union. For triples meeting in just one point, conjugating the second by the first gives a pair meeting in two points.

   Fix a moved point $x$. Conjugate $a$ by a uniform member of $Y_x$ to obtain $b$. The intersection $I$ of their supports has expected size $1+(m-1)^2/(n-1)$. If $b$ fixes $x^a$, it cannot commute with $a$, since $b$ moves $x$.

   The commutator moves at most $3|I|$ points. Indeed the two products can differ only at points of $I$, points carried into $I$ by $a$ or points carried into $I$ by $b$.

   The probability that $b$ moves $x^a$ is $(m-1)/(n-1)$. On the complementary event the commutator is nonidentity and must move at least $m$ points. The preceding upper bound on its support yields

   $$
   \begin{aligned}
      m\left(1-\frac{m-1}{n-1}\right)
         &\le3\left(1+\frac{(m-1)^2}{n-1}\right),\\
      (n-1)(m-3)&\le(m-1)(4m-3).
   \end{aligned}
   $$

   Since $m-3\ge m/4$ and $4m-3<4m$, we get $n-1<16(m-1)$ and hence $n\le16m$.

2. **Element orders.** For $g\in Y$ of order $q$, every prime $p\mid q$ gives a nonidentity power $g^{q/p}$. Each point it moves has period under $g$ divisible by the full $p$-part of $q$. There are at least $n/16$ such points. Taking valuations at all primes gives

   $$
                    q^n\mid\left(\prod_x |x^{\langle g\rangle}|\right)^{16},
                    \qquad q\le n^{16}.
   $$

   The element order bound passes to all sections of $Y$. No such section contains $A_v$ for $v\ge(64h)^2$. In that degree use disjoint cycles of lengths $2,\ldots,64h$ and square their product to obtain an even permutation. Its order is at least half of $\operatorname{lcm}(1,\ldots,64h)$, hence exceeds $n^{16}$. Indeed every $\binom{u}{j}$ divides $\operatorname{lcm}(1,\ldots,u)$ by the factorial valuation formula, since each power of a prime contributes at most one to that valuation. Thus $2^u\le(u+1)\operatorname{lcm}(1,\ldots,u)$, and $64h+1\le2^{32h}$.

3. **Orders on short sets.** Every faithful permutation representation of a section on $v\ge1$ points has order at most $k^{v-1}$. For a primitive image containing $A_v$ use $v!\le v^{v-1}$ and $v\le k$. For any other primitive image the coarse estimate $2^{97v}\le k^{v-1}$ suffices for $v\ge2$. Pass to arbitrary actions by the orbit and block argument of [primitive](#2_groups/2_sections::lem::primitive).

4. **Splitting pairs.** While the pointwise stabilizer of the chosen set has an orbit of size greater than $n/2$, add a point of that orbit. After $j$ additions denote the pointwise and setwise stabilizers by $D$ and $E$. The orbit-stabilizer formula at successive steps bounds $[Y:D]$ from below. The image $E/D$ acts faithfully on the chosen $j$ points. For $j\ge1$, step 3 gives

   $$
       (n/2)^j\le[Y:D]=[Y:E][E:D]\le\binom nj k^j\le n^j k^j/j!.
   $$

   Thus $(j/3)^j\le j!\le(2k)^j$, so $j\le6k$. This also holds if no point was needed.

   At termination an orbit partition with sizes $s_i\le n/2$ has at most $\sum_i s_i(s_i-1)\le n(n/2-1)$ ordered pairs of distinct elements within its parts. By double transitivity every fixed ordered pair therefore stays together under a random translate with probability at most $1/2$.

   Intersect the stabilizers of $2h$ independent translates. A pair in one orbit of this intersection stays together for every translate. The expected number of such pairs is bounded by $n(n-1)2^{-2h}<1$. Some choice has none. Its union is a base of size at most $2h\cdot6k$. This is an existence argument and requires no random choices in the algorithms. $\blacksquare$

---

<a id="2_groups/2_sections::thm::cubic"></a>`thm::cubic`

**Theorem (Cubic logarithmic test).**

Let $Y\le S_n$ map onto a nonabelian simple group $T$ by $f$. A nonempty set of at most
$$
       p(n)=12(2^{194}+4096)(1+\lfloor\log n\rfloor)^3+1
$$
points has pointwise stabilizer with proper image in $T$. This proof uses no estimate on outer automorphisms.

**Proof.**

1. **Reductions.** Use the orbit and block reductions in part 1 of [short_points](#2_groups/2_sections::thm::short_points), which require only [normal_images](#2_groups/2_sections::lem::normal_images). They decrease the degree without adding points. In a primitive action, if a point stabilizer already has proper image, take that point. Otherwise every $Y_x$ maps onto $T$.

2. **A small suborbit.** If the action is not doubly transitive, choose a nondiagonal orbit of ordered pairs of minimum valency. Both it and its reverse have the same valency $v\le n/2$. For every point $x$ choose a normal subgroup $J_x$ of $Y_x$ minimal among those mapping onto $T$. Any normal subgroup of $J_x$ mapping onto $T$ equals $J_x$. Indeed intersect its $Y_x$-conjugates, all normal in $J_x$, and use [normal_images](#2_groups/2_sections::lem::normal_images) and minimality.

   For the action of $Y_x$ on either neighbor set, its kernel is killed by $f$ or contains $J_x$, again by [normal_images](#2_groups/2_sections::lem::normal_images). If a kernel is killed, use induction on those $v$ neighbors, adding $x$. This fits because $p(v)+1\le p(n)$.

   Otherwise for every adjacent $x,y$, the groups $J_x,J_y$ each fix both points, so normalize each other. Their intersection maps onto $T$ because it contains their commutator. The minimality argument gives $J_x=J_y$. By primitivity the underlying graph is connected. The common subgroup fixes every point, a contradiction.

3. **Double transitivity.** Take the entire set for $n<5$. For $n\ge5$ and $A_n\le Y$, any nontrivial normal subgroup contains $A_n$ by simplicity and its trivial centralizer. Thus $f$ is injective and one point suffices. Otherwise use [double](#2_groups/2_sections::lem::double), adding one point if necessary. The bound follows from $h\ge1$. $\blacksquare$
