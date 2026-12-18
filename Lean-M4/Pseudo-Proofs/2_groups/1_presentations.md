---
namespace: 2_groups/1_presentations
imports:
  - ../1_model/1_target.md
---

# Graphs, permutation quotients and cosets

Graphs are finite, simple and undirected. We use right group actions and base-two logarithms. A transporter routine returns the entire coset, including generators for its source stabilizer, or certifies emptiness. This output convention matters when several conditions are imposed in succession.

In a right action, $x^{gh}=(x^g)^h$. If $x^z=y$, then $x^g=y$ exactly when $gz^{-1}$ fixes $x$. Thus a successful search returns $H_xz$, where $H_x$ is the source stabilizer. To add a second condition $u^g=v$, search inside $H_x$ for maps taking $u$ to $v^{z^{-1}}$, then restore $z$ on the right. Keeping just $z$ after the first search could lose all solutions to the second.

## Input and output

<a id="2_groups/1_presentations::def::graph_time"></a>`def::graph_time` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform)

**Definition (Maximum-degree running time).**
For a fixed algorithm write $T(n,d)$ for the maximum charged cost over all presentations of a graph pair<sup>[instance](../1_model/1_target.md#1_model/1_target::def::instance)</sup> of order $n$ and maximum degree at most $d$. We use the one-based working labels of [padding](../1_model/1_target.md#1_model/1_target::lem::padding). Use the shifted parameters $d+2,n+2$ throughout, so the target of [uniform](../1_model/1_target.md#1_model/1_target::def::uniform) includes $d=0$ and $n<2$. The algorithm computes the measured degree on the input and receives no promised upper bound. The charge includes both generator lists even on a negative instance. We measure the complete reply unless the decision and witness output is specified separately.

---

<a id="2_groups/1_presentations::def::presentation"></a>`def::presentation`

**Definition (Permutation quotient and size).**
A permutation quotient $H=L/D$ consists of a permutation cover $L\leq\operatorname{Sym}(\Omega)$ and a normal denominator $D\trianglelefteq L$, given by generators. We represent elements by lifts, subgroups by full preimages and a right coset $Au$ by generators and one representative. A homomorphism or auxiliary action given by generator images is promised to respect the specified relations and to kill the denominator.

For elementary subroutines, $U\ge 16$ bounds the full input length, all permutation degrees including fixed points and all dimensions. Finite fields are supplied by a basis and arithmetic over a prime field, with the characteristic charged in unary when so stated. Lists and action tables are explicit. A coset label is given by its domains, subgroup generators and one representative. A list with a common subgroup stores its generators only once. Compress groups before passing them to another subroutine.

A subgroup or coset reply must also be compressed on the supplied cover. In degree $v$ the callee returns at most $(v+1)^2$ permutations generating the full preimage and, for a nonempty coset, one representative. An empty answer is a separate flag. The callee pays for compression and writing. The caller pays for reading the reply and any subsequent lift.

Concretely, if $\pi:L\to L/D$ and $B\le L/D$, the stored subgroup is $\pi^{-1}(B)$. To store the preimage of $Bw$, take this subgroup and any lift of $w$. Every other lift differs by a member of $D\le\pi^{-1}(B)$. A homomorphism given on generators can be evaluated on a word by sharing intermediate products. We call this list of products and inverses a straight-line program.

---

<a id="2_groups/1_presentations::def::intersection"></a>`def::intersection` << [def::presentation](#2_groups/1_presentations::def::presentation)

**Definition (Internal coset intersection).**
The problem $\operatorname{CI}(H)$ asks for the intersection of $Au$ and $Bv$ inside $H$. A nonempty answer is represented as $(A\cap B)w$ for any witness $w$. Quotient maps use full preimages. Equality of two elements in a common image is often imposed by testing membership in the diagonal subgroup of the square.

---

<a id="2_groups/1_presentations::def::table"></a>`def::table` << [def::presentation](#2_groups/1_presentations::def::presentation)

**Definition (Compatible table).**
Let $H$ act on a finite set $\Lambda$. An entry $T_{ij}\subseteq H$ is empty or a coset. We require
$$
 t\in T_{ij}\ \Longrightarrow\ i^t=j,\qquad
 T_{ij}T_{i'j}^{-1}T_{i'j'}\subseteq T_{ij'}.
$$
A solution is one $h\in H$ such that $h\in T_{i,i^h}$ for every row $i$. The string case has colors $a_i,b_i$ and entry $\{t\in H:i^t=j\}$ when $a_i=b_j$, with an empty entry otherwise.

For example, the three occupied entries in the rectangle condition can be read along the path $i\to j\leftarrow i'\to j'$. For a string their colors satisfy $a_i=b_j=a_{i'}=b_{j'}$. The product along that path sends $i$ to $j'$ in the correct order, proving compatibility. Setting $i'=i$ and $j'=j$ shows that each nonempty entry is closed under $gh^{-1}k$.

---

<a id="2_groups/1_presentations::lem::solution_coset"></a>`lem::solution_coset` << [def::table](#2_groups/1_presentations::def::table)

**Lemma (Ternary closure).**
The matches of a compatible table are empty or a right coset. This holds even when the action on the rows has a kernel.

**Proof.**

Let $S$ be the set of matches. For $g,h,k\in S$ and a row $i$, put $j=i^g$, $i'=j^{h^{-1}}$ and $j'=(i')^k$. Compatibility gives $gh^{-1}k\in T_{ij'}$, and $i^{gh^{-1}k}=j'$. This proves $SS^{-1}S\subseteq S$.

If $S$ is nonempty choose $w\in S$. The set $Sw^{-1}$ contains the identity. For $g,h\in S$ the quotient $(gw^{-1})(hw^{-1})^{-1}=(gh^{-1}w)w^{-1}$ belongs to it. Thus it is a subgroup and $S=(Sw^{-1})w$. The last argument applies to any nonempty subset of a group closed under this ternary operation. $\blacksquare$

---

## Groups with restricted composition factors

<a id="2_groups/1_presentations::def::composition"></a>`def::composition`

**Definition (Composition restrictions).**
Write $\widehat\Gamma_d$ for the finite groups whose simple composition factors all embed in $S_d$, and $\Gamma_d$ when this is required only of nonabelian factors.

---

<a id="2_groups/1_presentations::lem::section"></a>`lem::section` << [def::composition](#2_groups/1_presentations::def::composition)

**Lemma (Closure under sections and extensions).**
Both classes are closed under taking subgroups, quotients and extensions.

**Proof.**

1. **Simple sections.** Let $T$ be a simple section of $S_d$. Choose a subgroup $J\le S_d$ of least order admitting a surjection $f:J\to T$. Since $T$ is nontrivial, $J$ moves some point $x$. Its stabilizer $J_x$ is proper, so minimality gives $f(J_x)<T$. Moreover,

   $$
                 [T:f(J_x)]=[J:J_x\ker f]\le [J:J_x]\le d.
   $$

   The kernel of the action of $T$ on the right cosets of $f(J_x)$ is normal in $T$ and contained in this proper subgroup. It is trivial by simplicity, giving an embedding into $S_d$ after adding fixed points if needed. Minimality is used only in the proof. No search for $J$ is required.

2. **Composition series.** Intersect a composition series of the ambient group with the given subgroup and refine each resulting section to simple factors. Each factor is a simple section of a former factor. A cyclic factor of prime order can only contribute itself. Quotients and extensions use the composition factors below and above a normal subgroup. $\blacksquare$

---

<a id="2_groups/1_presentations::def::parameters"></a>`def::parameters` << [def::composition](#2_groups/1_presentations::def::composition)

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

<a id="2_groups/1_presentations::lem::sift"></a>`lem::sift` << [def::presentation](#2_groups/1_presentations::def::presentation)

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

<a id="2_groups/1_presentations::lem::maps"></a>`lem::maps` << [def::presentation](#2_groups/1_presentations::def::presentation)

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

The paired action has degree at most $2U$. Retain compressed generators on the covers by [sift](#2_groups/1_presentations::lem::sift). Evaluate each membership program on the current actions before moving to new generators. The covers remain fixed and there are polynomially many strict enlargements. $\blacksquare$

---

<a id="2_groups/1_presentations::lem::blocks"></a>`lem::blocks` << [def::presentation](#2_groups/1_presentations::def::presentation)

**Lemma (Primitive block action).**
On a transitive explicit action of size $m>1$ one can find a proper invariant partition into $b\ge 2$ equal parts such that the induced action on parts is primitive. This costs $U^{O(1)}$ bit operations, including the block kernel and lifts of its quotient generators. The singleton partition is allowed.

**Proof.**

1. **Invariant partitions.** Begin with singleton classes. For each pair of distinct classes merge them and close the resulting equivalence relation under all generators and inverses, repeatedly merging images of equivalent pairs. This finds the least invariant coarsening making that merger. Retain a nonuniversal result and restart. Stop when no pair succeeds. Any proper further coarsening would have furnished a successful pair. Transitivity gives equal sizes and the absence of a further partition gives primitivity.

2. **Cost.** Each closure uses fewer than $m$ successful mergers. The search makes fewer than $m^3$ attempts. Scanning all ordered point pairs for all generators at each step and applying [maps](#2_groups/1_presentations::lem::maps) to the induced action gives the stated cost. $\blacksquare$

---

## Alignment, projection and diagonal tests

<a id="2_groups/1_presentations::lem::cosets"></a>`lem::cosets` << [def::intersection](#2_groups/1_presentations::def::intersection), [def::table](#2_groups/1_presentations::def::table)

**Lemma (Aligning, combining and pulling back).**
The following operations preserve exact answers. In part 1, restricting entries uses one internal intersection per entry. Computing a block entry is charged to the corresponding matching routine on its members.

1. Restrict all table entries to a common coset, and align the target by its representative. One can also compute entries between whole blocks from the matches between their respective members, whenever the group permutes the blocks.
2. Given a union known to be empty or a coset, combine the separate coset answers with generator operations alone.
3. Given a homomorphism, pull back a coset contained in its image. For a problem on a section $A/B$ of $G$, intersection can be done by one $\operatorname{CI}(G)$ query. A diagonal test in $(A/B)^2$ can be done by one diagonal test in $G^2$.

**Proof.**

1. **Alignment and blocks.** The condition $TT^{-1}T=T$ for a nonempty coset preserves ternary closure when all entries are intersected with $T$. For $T=Dz$ replace an entry from $i$ to $j$ by $(T_{ij}\cap T)z^{-1}$ from $i$ to $j^{z^{-1}}$. Products around an inverse cancel the extra $z$ and $z^{-1}$, giving compatibility in $D$. For blocks follow every point under the same three maps. The resulting block entry has ternary closure with itself and hence is empty or a coset by the calculation in [solution_coset](#2_groups/1_presentations::lem::solution_coset). This also works between two subsets, requiring a bijection and permitting only the specified target rows.

2. **Union.** If any branch is nonempty choose its representative $w$. Generate from all branch subgroups and $w_iw^{-1}$ over the nonempty representatives. These elements lie in the group of the promised union translated by $w^{-1}$ and contain all the translated branch cosets. Return the generated group times $w$.

3. **Pullback.** Lift one representative and the subgroup generators and adjoin the kernel by [maps](#2_groups/1_presentations::lem::maps). If containment in the image is unknown, the required prior intersection with that image must be charged. For $A/B$ take full preimages in $A$ and compute the intersection in $G$, then project. For a diagonal test on a coset in $(A/B)^2$ take its full preimage in $A^2$. Each equal pair modulo $B$ has a common lift in that preimage. Testing the diagonal in $G^2$ and projecting therefore suffices. $\blacksquare$

---

<a id="2_groups/1_presentations::lem::agreement"></a>`lem::agreement` << [def::intersection](#2_groups/1_presentations::def::intersection)

**Lemma (Agreement in a common image).**
Given cosets $A_i z_i$ in two groups with maps $\pi_i$ to a common group, one intersection of their images and polynomial work return all pairs $(x_1,x_2)$ in those cosets with $\pi_1(x_1)=\pi_2(x_2)$.

**Proof.**

Reject an empty intersection. Otherwise write the answer as $Dw$, where $D=\pi_1(A_1)\cap\pi_2(A_2)$. Lift $w\pi_i(z_i)^{-1}$ to $a_i\in A_i$ and put $w_i=a_i z_i$. The answer is
$$
 \{(h_1,h_2)\in A_1\times A_2:\pi_1(h_1)=\pi_2(h_2)\}(w_1,w_2).
$$
For the subgroup, lift each generator of $D$ to a pair, then adjoin the two kernels separately. Removing a word for the common image leaves an element of the product of the kernels. This proves generation and gives the asserted cost by [maps](#2_groups/1_presentations::lem::maps). In particular both entries of a returned pair have the **same** image, even when the intersection contains many choices of that image. $\blacksquare$

---

<a id="2_groups/1_presentations::def::string_bound"></a>`def::string_bound` << [def::presentation](#2_groups/1_presentations::def::presentation)

**Definition (A string bound).**
For a fixed integer $\nu\ge1$, a string bound of exponent $\nu$ means a deterministic decision algorithm for two binary strings on $t$ positions under an arbitrary permutation group on those positions given by generators. It must work on every subgroup as well, in
$$
                       2^{O(\log^\nu(t+2))}U^{O(1)}
$$
bit operations. Here $U$ includes the generator lists. We will supply the algorithm separately for each graph conclusion.

---

<a id="2_groups/1_presentations::lem::binary"></a>`lem::binary` << [def::presentation](#2_groups/1_presentations::def::presentation), [def::string_bound](#2_groups/1_presentations::def::string_bound)

**Lemma (From decision to a full string transporter).**
Given [string_bound](#2_groups/1_presentations::def::string_bound) of exponent $\nu$, the full transporter, including a compressed generating list for the source stabilizer, costs
$$
                       U^{O(1)}+2^{O(\log^\nu(t+2))}
$$
bit operations. The same estimate applies to an action supplied by a map into the permutation group on the $t$ positions.

**Proof.**

For a coset $Hq$ move the target back by $q^{-1}$. First test the full input and return the empty answer if the test fails. On an empty domain the identity is the only image permutation. To construct a witness otherwise, process the points in order. Partition the surviving coset by the possible images of the next point, using its stabilizer and orbit. Keep any part with a positive decision. After the last point a positive part determines one permutation.

For the stabilizer compare the source with itself. At each prefix, restrict the ambient group to its pointwise stabilizer. For every possible image of the next point, recover one witness when possible. These witnesses form a transversal for the next link of the source stabilizer chain. Removing successive transversal elements expresses every stabilizer element as a product of the recovered permutations. The original witness now gives the right coset.

Perform this search in the permutation image. By [sift](#2_groups/1_presentations::lem::sift) each decision instance uses at most $t^2$ generators and $O((t+2)^3\log(t+2))$ bits. The polynomial number of decisions preserves the claimed bound. For a map, use [cosets](#2_groups/1_presentations::lem::cosets) once to lift the image answer and include the kernel. These conversions cost $U^{O(1)}$. $\blacksquare$

---

<a id="2_groups/1_presentations::cor::cubic_strings"></a>`cor::cubic_strings` << [def::presentation](#2_groups/1_presentations::def::presentation), [def::string_bound](#2_groups/1_presentations::def::string_bound)

**Corollary (Cubic logarithm for strings).**
The exponent $\nu=3$ is available for full string transport.

**Proof.**
The string decision theorem of [Babai](../references.md#references::ref::Babai) with the time estimate of [Helfgott](../references.md#references::ref::Helfgott) gives [string_bound](#2_groups/1_presentations::def::string_bound) for $\nu=3$. Apply [binary](#2_groups/1_presentations::lem::binary). The enumeration argument uses only this exponent. Any fixed exponent with its own uniform implementation would also suffice here, since each fixed power of a logarithm grows more slowly than $d$. $\blacksquare$

---

<a id="2_groups/1_presentations::cor::square_strings"></a>`cor::square_strings` << [def::presentation](#2_groups/1_presentations::def::presentation), [def::string_bound](#2_groups/1_presentations::def::string_bound)

**Corollary (Squared logarithm for strings).**
The exponent $\nu=2$ is available for full string transport.

**Proof.**
Use the arbitrary-group string algorithm of [HJ](../references.md#references::ref::HJ). On the permutation image it returns either emptiness or a map and generators of the color-preserving subgroup. This gives [string_bound](#2_groups/1_presentations::def::string_bound) with $\nu=2$ and already supplies the full answer there. Compress the input generators by [sift](#2_groups/1_presentations::lem::sift) to make their length polynomial in $t+2$. Lift once with the full kernel as in [binary](#2_groups/1_presentations::lem::binary). The same time estimate follows. $\blacksquare$

---

<a id="2_groups/1_presentations::lem::product"></a>`lem::product` << [def::intersection](#2_groups/1_presentations::def::intersection), [def::string_bound](#2_groups/1_presentations::def::string_bound)

**Lemma (One extra coordinate).**
Intersection in a subgroup of $G\times P$ requires at most one intersection in $G$ and one diagonal test on a coset in $P^2$, plus polynomial work. If $P$ acts faithfully on $v$ points, everything after the first intersection costs, given [string_bound](#2_groups/1_presentations::def::string_bound) of exponent $\nu$, at most $U^{O(1)}+2^{O(\log^\nu(v+2))}$.

**Proof.**

Apply [agreement](#2_groups/1_presentations::lem::agreement) to the first coordinates. Map the surviving pair coset to the two $P$-coordinates. Impose equality there and pull the result back to the **pair coset** by [cosets](#2_groups/1_presentations::lem::cosets). Both entries of each remaining pair now agree in both coordinates. Projecting to either entry returns the original intersection.

On a faithful domain $E$ the condition $a=b$ is equivalent to $(a,b)$ preserving $\{(e,e):e\in E\}$. Use [binary](#2_groups/1_presentations::lem::binary) on the characteristic string of this set in $E^2$, moving the target back by the paired representative. Since $\log(v^2+2)=O(\log(v+2))$, this gives the estimate. $\blacksquare$

---

<a id="2_groups/1_presentations::lem::absorb"></a>`lem::absorb`

**Lemma (Absorbing powers of logarithms).**
For fixed $A,j>0$ there is a constant $B$ with $A\log^j(x+1)\le x+B$ for all $x\ge1$. In particular, for $d\ge1$ and $N\ge 16$ every fixed polynomial in $\log(d+2)$ and $\log(1+\log N)$ is $O(d+\log N)$ in absolute value.

**Proof.**

The ratio $\log^j(x+1)/x$ tends to zero. On the remaining compact interval the excess is bounded. For the polynomial bound take $x=\max(d+1,\log N)$ and bound each monomial by a fixed power of $\log(x+1)$. $\blacksquare$
