---
namespace: 1_groups/1_presentations
imports: []
---

# Graphs, permutation quotients and cosets

Graphs are finite, simple and undirected. We use right group actions and base-two logarithms. A transporter routine returns the entire coset, including generators for its source stabilizer, or certifies emptiness. This output convention matters when several conditions are imposed in succession.

In a right action, $x^{gh}=(x^g)^h$. If $x^z=y$, then $x^g=y$ exactly when $gz^{-1}$ fixes $x$. Thus a successful search returns $H_xz$, where $H_x$ is the source stabilizer. To add a second condition $u^g=v$, search inside $H_x$ for maps taking $u$ to $v^{z^{-1}}$, then restore $z$ on the right. Keeping just $z$ after the first search could lose all solutions to the second.

## Input and output

<a id="1_groups/1_presentations::def::graph_time"></a>`def::graph_time`

**Definition (Maximum-degree running time).**
For a fixed deterministic algorithm, $T(n,d)$ is the maximum cost on two graphs of order $n$ and maximum degree at most $d$, including all presentations. A positive answer must include a bijection preserving adjacency in both directions. A negative answer means that no such map exists. We charge bit operations on a random access machine, including the bits for addresses. Adjacency lists have labels in $\{1,\ldots,n\}$.

A fixed-parameter bound has the form
$$
 T(n,d)\le f(d)(n+2)^C.
$$
The exponent $C$ is a single absolute constant. The algorithm is uniform in $d$.

---

<a id="1_groups/1_presentations::def::presentation"></a>`def::presentation`

**Definition (Permutation quotient and size).**
A permutation quotient $H=L/D$ consists of a permutation cover $L\leq\operatorname{Sym}(\Omega)$ and a normal denominator $D\trianglelefteq L$, given by generators. We represent elements by lifts, subgroups by full preimages and a right coset $Au$ by generators and one representative. A homomorphism or auxiliary action given by generator images is promised to respect the specified relations and to kill the denominator.

For elementary subroutines, $U\ge 16$ bounds the full input length, all permutation degrees including fixed points and all dimensions. Finite fields are supplied by a basis and arithmetic over a prime field, with the characteristic charged in unary when so stated. Lists and action tables are explicit. A coset label is given by its domains, subgroup generators and one representative. A list with a common subgroup stores its generators only once. Recursively stored groups are compressed before they are passed to another subroutine.

Concretely, if $\pi:L\to L/D$ and $B\le L/D$, the stored subgroup is $\pi^{-1}(B)$. To store the preimage of $Bw$, take this subgroup and any lift of $w$. Every other lift differs by a member of $D\le\pi^{-1}(B)$. A homomorphism given on generators can be evaluated on a word by sharing intermediate products. We call this list of products and inverses a straight-line program.

---

<a id="1_groups/1_presentations::def::intersection"></a>`def::intersection` << [def::presentation](#1_groups/1_presentations::def::presentation)

**Definition (Internal coset intersection).**
The problem $\operatorname{CI}(H)$ asks for the intersection of $Au$ and $Bv$ inside $H$. A nonempty answer is represented as $(A\cap B)w$ for any witness $w$. Quotient maps use full preimages. Equality of two elements in a common image is often imposed by testing membership in the diagonal subgroup of the square.

---

<a id="1_groups/1_presentations::def::table"></a>`def::table` << [def::presentation](#1_groups/1_presentations::def::presentation)

**Definition (Compatible table).**
Let $H$ act on a finite set $\Lambda$. An entry $T_{ij}\subseteq H$ is empty or a coset. We require
$$
 t\in T_{ij}\ \Longrightarrow\ i^t=j,\qquad
 T_{ij}T_{i'j}^{-1}T_{i'j'}\subseteq T_{ij'}.
$$
A solution is one $h\in H$ such that $h\in T_{i,i^h}$ for every row $i$. The string case has colors $a_i,b_i$ and entry $\{t\in H:i^t=j\}$ when $a_i=b_j$, with an empty entry otherwise.

For example, the three occupied entries in the rectangle condition can be read along the path $i\to j\leftarrow i'\to j'$. For a string their colors satisfy $a_i=b_j=a_{i'}=b_{j'}$. The product along that path sends $i$ to $j'$ in the correct order, proving compatibility. Setting $i'=i$ and $j'=j$ shows that each nonempty entry is closed under $gh^{-1}k$.

---

<a id="1_groups/1_presentations::lem::solution_coset"></a>`lem::solution_coset` << [def::table](#1_groups/1_presentations::def::table)

**Lemma (Ternary closure).**
The matches of a compatible table are empty or a right coset. This holds even when the action on the rows has a kernel.

**Proof.**

Let $S$ be the set of matches. For $g,h,k\in S$ and a row $i$, put $j=i^g$, $i'=j^{h^{-1}}$ and $j'=(i')^k$. Compatibility gives $gh^{-1}k\in T_{ij'}$, and $i^{gh^{-1}k}=j'$. This proves $SS^{-1}S\subseteq S$.

If $S$ is nonempty choose $w\in S$. The set $Sw^{-1}$ contains the identity. For $g,h\in S$ the quotient $(gw^{-1})(hw^{-1})^{-1}=(gh^{-1}w)w^{-1}$ belongs to it. Thus it is a subgroup and $S=(Sw^{-1})w$. The last argument applies to any nonempty subset of a group closed under this ternary operation. $\blacksquare$

---

## Groups with restricted composition factors

<a id="1_groups/1_presentations::def::composition"></a>`def::composition`

**Definition (Composition restrictions).**
Write $\widehat\Gamma_d$ for the finite groups whose simple composition factors all embed in $S_d$, and $\Gamma_d$ when this is required only of nonabelian factors.

---

<a id="1_groups/1_presentations::lem::section"></a>`lem::section` << [def::composition](#1_groups/1_presentations::def::composition)

**Lemma (Closure under sections and extensions).**
Both classes are closed under taking subgroups, quotients and extensions.

**Proof.**

1. **Simple sections.** Consider first a simple quotient $S$ of a subgroup $J$ of $S_d$. Choose a moved point if $J$ is nontrivial. If its stabilizer still maps onto $S$, repeat in a strictly smaller subgroup. Otherwise the stabilizer image is a proper subgroup of index at most $d$ in $S$. The coset action is faithful by simplicity. This proves the assertion for simple sections of $S_d$.

   For clarity, if $f:J\to S$ is the current surjection and $J_x$ is the point stabilizer, then

   $$
                 [S:f(J_x)]=[J:J_x\ker f]\le [J:J_x]\le d.
   $$

   In the proper-image case the kernel of the coset action is normal in $S$ and contained in that proper subgroup. It is therefore trivial. In the full-image case replacing $J$ by $J_x$ preserves surjectivity. A strictly decreasing sequence cannot reach the trivial group while surjecting onto $S$.

2. **Composition series.** Intersect a composition series of the ambient group with the given subgroup and refine each resulting section to simple factors. Each factor is a simple section of a former factor. A cyclic factor of prime order can only contribute itself. Quotients and extensions use the composition factors below and above a normal subgroup. $\blacksquare$

---

<a id="1_groups/1_presentations::def::parameters"></a>`def::parameters` << [def::composition](#1_groups/1_presentations::def::composition)

**Definition (Simple factors).**
For a finite group $G$ put
$$
 \eta(G)=\max\bigl(\{2\}\cup\{\lceil\log|T|\rceil:T\text{ a nonabelian composition factor of }G\}\bigr),
 \qquad
 \beta(G)=\prod_{T\text{ nonabelian}}|T|.
$$
The product runs over a composition series with multiplicity. Write $\eta_d=\max(2,\lceil\log(d!)\rceil)$. Both functions are monotone on sections. Indeed on restricting a composition series to a subgroup, all the new factors from one old link have product of orders at most the order of that link. The product $\beta$ is multiplicative in extensions and $\eta$ takes the maximum in extensions. For $\Gamma_d$ groups we have $\eta(G)\le\eta_d$.

---

## Computations on covers

<a id="1_groups/1_presentations::lem::sift"></a>`lem::sift` << [def::presentation](#1_groups/1_presentations::def::presentation)

**Lemma (Stabilizers and presentations).**
For a cover of degree $v\le U$, constructive membership, order, pointwise stabilizers, generator compression and a presentation by straight-line relators cost $U^{O(1)}$ bit operations. The presentation may be expressed on the supplied generators. One can retain at most $v^2$ generators for a subgroup. The same operations on a quotient, with stabilizers taken in explicit actions of the quotient, cost $U^{O(1)}$.

**Proof.**

1. **Stabilizer chain.** Use the stabilizer-chain method<sup>[FHL](../references.md#references::ref::FHL)</sup>. Order the points and start with a list of generators. Discard identity permutations, recording a trivializing relator for each such input letter. Thus the list at the level after the final point is empty. At level $i$, use the members of the list fixing points $1,\ldots,i-1$ to generate a group $H_i$. Compute the orbit of $i$ by breadth-first search and representatives $r_a$ of its points, with $r_i=1$. For each generator or inverse $s$ at this level and each orbit point $a$, form

   $$
                            r_a s r_{a^s}^{-1}.
   $$

   These elements generate the stabilizer of $i$ in $H_i$. Indeed, a word fixing $i$ factors by inserting the representative and its inverse at each intermediate orbit point.

2. **Sifting.** Starting one level below, reduce each such element by multiplying on the right by the inverse representative for the current image of the current point. A missing image gives a residual permutation. Add it to the list, keep all previous generators and recompute. This strictly increases at least one orbit, and none decreases. There are at most $v^2$ additions.

   More explicitly, a residual at level $j$ fixes all points before $j$ and sends $j$ outside the current orbit there. It belongs to the original group since every operation was a product or inverse of known elements. Adding it enlarges that level's orbit without changing the group at the first level. The sum of the orbit lengths at all levels is at most $v^2$. This bounds the number of rebuilds even though some lower stabilizers can change after a rebuild.

   At termination every stabilizer is the group at the next level, by the factorization just given. This proves membership by reduction, order by multiplication of orbit lengths, and the pointwise stabilizer assertion by ordering the specified points first. One may further compress any list by retaining a generator only if the subgroup grows. The number retained is bounded by $\log(v!)\le v^2$.

3. **Relators.** Use temporary letters for generators added in the computation, with defining relators. For every transversal product $r_a s$ impose the relation to its lower-level reduction followed by $r_{a^s}$. These are valid relators. They suffice since every word at a level can now be rewritten as a lower-level word followed by one transversal element. Induction from the last level bounds the order of the presented group by the product of the orbit lengths, which equals the order of its permutation image. Substitution eliminates the temporary letters if products are shared as straight-line programs.

   Here and below the trivial group needs no generators. At most $O(U^2)$ rebuilds have $U$ levels, $O(U^2)$ letters and $O(U^3)$ products per level. A reduction uses at most $U$ permutations from stored lists, on arrays of length at most $U$. Recording every product, its inverse and the straight-line evaluation takes polynomial space and time before list compression. Running membership once for each of $O(U^2)$ letters, and allowing extra scans to apply relators, stays below the asserted bound.

4. **Quotients.** For $L/D$ use membership in the full preimage, evaluating a word modulo $D$, and divide orders. Add generator words of $D$ as relators. If a requested point action is on an additional domain, adjoin that domain to the permutation cover. To express elements using a specified generating list modulo $D$, include generators of $D$ in the membership calculation and discard those letters after evaluation in the quotient. $\blacksquare$

---

<a id="1_groups/1_presentations::lem::maps"></a>`lem::maps` << [def::presentation](#1_groups/1_presentations::def::presentation)

**Lemma (Maps, linear coordinates and normal closures).**
On input of size $U$, the following take $U^{O(1)}$ bit operations.

1. Find the image, kernel and lifts for a homomorphism between permutation quotients. Pull back a subgroup supplied inside the image.
2. Compute normal closures, commutators of normal subgroups, successive derived groups, and intersections with normalized subgroups.
3. Compute a basis, coordinates and induced actions on a given elementary abelian section.

**Proof.**

1. **The graph of a map.** Given $\phi:L/D\to K/E$, pair every generating lift of $L/D$ with one lift of its image. Add $D\times E$. The group generated in $L\times K$ is exactly

   $$
                \{(a,b):\phi(aD)=bE\}.
   $$

   Inclusion in this set follows from the homomorphism law. Conversely a word for $aD$ gives a pair whose coordinates can be corrected independently by $D$ and $E$. On the disjoint union of the two cover domains, fix the second domain pointwise. The remaining pairs are precisely $(a,1)$ with $\phi(aD)=E$. Their first projections generate the kernel preimage.

   To lift an element of the image, express a representative of its second coordinate by constructive membership, including $E$ in the list. Evaluate the same program on the paired lifts. Lifting generators of a subgroup **inside** the image and adjoining the kernel gives its entire inverse image. An arbitrary subgroup of the codomain may require a prior intersection with the image.

2. **Normal operations.** Starting with the specified subgroup, add conjugates of its generators by ambient generators until no enlargement is possible. There are at most $v^2$ strict enlargements on a cover of degree $v$. For two normal subgroups the normal closure of the generator commutators gives the commutator subgroup, since their images commute modulo it. Iterate with both inputs equal, stopping at equality, to compute the derived series. For $A$ normalizing $B$, the kernel of the map $A\to\langle A,B\rangle/B$ is $A\cap B$. This uses part 1.

3. **Coordinates.** For $A/B$ elementary abelian, add a vector when the preimage generated together with $B$ grows. Independence and spanning follow. In a membership program over these vectors and $B$, compute exponent sums modulo the prime. Apply this to generator images to obtain all requested action matrices.

The paired action has degree at most $2U$. Retain compressed generators on the covers by [sift](#1_groups/1_presentations::lem::sift). Evaluate each membership program on the current actions before moving to new generators. The covers remain fixed and there are polynomially many strict enlargements. $\blacksquare$

---

<a id="1_groups/1_presentations::lem::blocks"></a>`lem::blocks` << [def::presentation](#1_groups/1_presentations::def::presentation)

**Lemma (Primitive block action).**
On a transitive explicit action of size $m>1$ one can find a proper invariant partition into $b\ge 2$ equal parts such that the induced action on parts is primitive. This costs $U^{O(1)}$ bit operations, including the block kernel and lifts of its quotient generators. The singleton partition is allowed.

**Proof.**

1. **Invariant partitions.** Begin with singleton classes. For each pair of distinct classes merge them and close the resulting equivalence relation under all generators and inverses, repeatedly merging images of equivalent pairs. This finds the least invariant coarsening making that merger. Retain a nonuniversal result and restart. Stop when no pair succeeds. Any proper further coarsening would have furnished a successful pair. Transitivity gives equal sizes and the absence of a further partition gives primitivity.

2. **Cost.** Each closure uses fewer than $m$ successful mergers. The search makes fewer than $m^3$ attempts. Scanning all ordered point pairs for all generators at each step and applying [maps](#1_groups/1_presentations::lem::maps) to the induced action gives the stated cost. $\blacksquare$

---

## Alignment, projection and diagonal tests

<a id="1_groups/1_presentations::lem::cosets"></a>`lem::cosets` << [def::intersection](#1_groups/1_presentations::def::intersection), [def::table](#1_groups/1_presentations::def::table)

**Lemma (Aligning, combining and pulling back).**
The following operations preserve exact answers. In part 1, restricting entries uses one internal intersection per entry. Computing a block entry is charged to the corresponding matching routine on its members.

1. Restrict all table entries to a common coset, and align the target by its representative. One can also compute entries between whole blocks from the matches between their respective members, whenever the group permutes the blocks.
2. Given a union known to be empty or a coset, combine the separate coset answers with generator operations alone.
3. Given a homomorphism, pull back a coset contained in its image. For a problem on a section $A/B$ of $G$, intersection can be done by one $\operatorname{CI}(G)$ query. A diagonal test in $(A/B)^2$ can be done by one diagonal test in $G^2$.

**Proof.**

1. **Alignment and blocks.** The condition $TT^{-1}T=T$ for a nonempty coset preserves ternary closure when all entries are intersected with $T$. For $T=Dz$ replace an entry from $i$ to $j$ by $(T_{ij}\cap T)z^{-1}$ from $i$ to $j^{z^{-1}}$. Products around an inverse cancel the extra $z$ and $z^{-1}$, giving compatibility in $D$. For blocks follow every point under the same three maps. The resulting block entry has ternary closure with itself and hence is empty or a coset by the calculation in [solution_coset](#1_groups/1_presentations::lem::solution_coset). This also works between two subsets, requiring a bijection and permitting only the specified target rows.

2. **Union.** If any branch is nonempty choose its representative $w$. Generate from all branch subgroups and $w_iw^{-1}$ over the nonempty representatives. These elements lie in the group of the promised union translated by $w^{-1}$ and contain all the translated branch cosets. Return the generated group times $w$.

3. **Pullback.** Lift one representative and the subgroup generators and adjoin the kernel by [maps](#1_groups/1_presentations::lem::maps). If containment in the image is unknown, the required prior intersection with that image must be charged. For $A/B$ take full preimages in $A$ and compute the intersection in $G$, then project. For a diagonal test on a coset in $(A/B)^2$ take its full preimage in $A^2$. Each equal pair modulo $B$ has a common lift in that preimage. Testing the diagonal in $G^2$ and projecting therefore suffices. $\blacksquare$

---

<a id="1_groups/1_presentations::lem::product"></a>`lem::product` << [def::intersection](#1_groups/1_presentations::def::intersection)

**Lemma (One extra coordinate).**
An intersection in any subgroup of $G\times P$ needs one intersection in $G$ and one test of the diagonal on a coset in $P^2$, plus generator operations. For a faithful $P$-action on $v$ explicit points the extra work, including compression and pullback, is at most

$$
             U^{O(1)}+2^{O(\log^c(v+2))}
$$

for an absolute constant $c$. The refined string bound permits $c=3$.

**Proof.**

1. **Projection.** Write the inputs as $A_1z_1,A_2z_2$, and let $\pi$ denote the first projection. Intersect their $\pi$-images in $G$. If this gives $Dw$, choose $w_i\in A_i z_i$ above $w$. In $A_1\times A_2$ form the subgroup

   $$
                  L=\{(a_1,a_2):\pi(a_1)=\pi(a_2)\}.
   $$

   Lift each generator of $D=\pi(A_1)\cap\pi(A_2)$ into both groups as a pair. Add the two kernels $\ker(\pi|_{A_i})$ separately in their respective coordinates. These generators give $L$ because after removing a word for the common projection the two residuals are in the kernels. Now $L(w_1,w_2)$ is exactly the set of candidate pairs agreeing in $G$. Empty projected intersection means immediate rejection.

2. **Diagonal test.** Map the candidate pairs to their two $P$-coordinates. The resulting coset $Kz\subseteq P^2$ retains any correlation between the coordinates. Let $E$ be the faithful domain and put $\Delta=\{(e,e):e\in E\}$. A pair $(a,b)$ preserves $\Delta$ if and only if $e^a=e^b$ for every $e$, hence if and only if $a=b$. We must therefore solve

   $$
                 \Delta^k=\Delta^{z^{-1}},\qquad k\in K,
   $$

   a binary string problem on $E^2$. Restore $z$ and pull the answer back through the map on the paired coset using [cosets](#1_groups/1_presentations::lem::cosets). Both components of each resulting pair are now equal. Either projection gives the desired intersection.

3. **A full coset from string isomorphism.** Use the arbitrary-group algorithm of [Babai](../references.md#references::ref::Babai). Even a decision procedure suffices. To ask for a solution in a coset $Hq$, move the target back by $q^{-1}$. At a point of the domain, partition $Hq$ by its possible images and keep one part for which the answer is positive. Each part is a coset of a point stabilizer. Continue through all points. The surviving permutation is unique in the faithful image.

   To obtain generators of the source stabilizer, repeat with source equal to target. For each prefix of the point order require that prefix fixed, try all possible images of the next point and recover one witness for each successful image. These are transversals down the stabilizer chain. Successive removal of the matching transversal expresses every stabilizer element in the recovered list. There are only polynomially many decision calls. If the original action has a kernel it is adjoined on pullback.

4. **Input size.** For $t=v^2$ points, [sift](#1_groups/1_presentations::lem::sift) compresses the faithful image to at most $t^2$ generators. The resulting string input takes $O((t+2)^3\log(t+2))$ bits. An absolute quasipolynomial exponent on that input gives $2^{O(\log^c(v+2))}$ for a fixed $c$, also after polynomially many calls. The analysis of the improved version in [Helfgott](../references.md#references::ref::Helfgott) gives the stated cubic option. Reading the original covers, computing the compressed maps and lifting all answers add polynomial work in $U$. $\blacksquare$

---

<a id="1_groups/1_presentations::lem::absorb"></a>`lem::absorb`

**Lemma (Absorbing powers of logarithms).**
For fixed $A,j>0$ there is a constant $B$ with $A\log^j(x+1)\le x+B$ for all $x\ge1$. In particular, for $d\ge1$ and $N\ge 16$ every fixed polynomial in $\log(d+2)$ and $\log(1+\log N)$ is $O(d+\log N)$ in absolute value.

**Proof.**

The ratio $\log^j(x+1)/x$ tends to zero. On the remaining compact interval the excess is bounded. For the polynomial bound take $x=\max(d+1,\log N)$ and bound each monomial by a fixed power of $\log(x+1)$. $\blacksquare$
