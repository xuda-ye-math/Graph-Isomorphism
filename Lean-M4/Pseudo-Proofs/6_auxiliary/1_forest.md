---
namespace: 6_auxiliary/1_forest
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
---

# Successive restrictions on the same letters

We control permutation work through a whole sequence of subgroup changes. The distinction between a subgroup for which we must try all cosets and a subgroup supplied by a necessary condition is essential. We keep the decomposition of the original letters throughout both kinds of change. All logarithms have base two and all actions are on the right.

For example, a test may return one necessary coset $Uu$ in $H$. Every solution outside $Uu$ has already been excluded. The algorithm can move the target by $u^{-1}$ and continue on $U$ without scanning $[H:U]$ branches. In contrast, if we replace $U$ by a convenient subgroup $V$ without a test excluding any of its cosets, we must try all $[U:V]$ possibilities. The bound in this module concerns the product of the latter indices along one path.

## Independent actions on narrow fibers

<a id="6_auxiliary/1_forest::def::series"></a>`def::series`

**Definition (Alternating series and local actions).**

A group has a large alternating series if it admits a subnormal series whose nontrivial factors are alternating groups of degrees at least $1024$. The trivial group is allowed. For normalization take a rooted forest with individually fixed roots. The local action at a vertex is the image of its stabilizer on its children. The forest is reduced for a group if every nontrivial local action is a full alternating group of degree at least $1024$. The leaves form a faithful domain.

Normal subgroups and quotients inherit the series by intersection and projection. Each resulting factor is a normal subgroup or quotient of the corresponding simple factor. The property passes to extensions by concatenation. It also passes to a subgroup projecting onto each of a finite list of such groups.

Project to one coordinate. The kernel projects normally onto its images in the other groups, so induction on the number of coordinates applies. Every group with this series is perfect, since an extension of perfect groups is perfect. Its center is trivial, since an abelian normal subgroup with this series is trivial.

---

<a id="6_auxiliary/1_forest::lem::narrow"></a>`lem::narrow` << [def::series](#6_auxiliary/1_forest::def::series), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (Separating aligned fibers).**

Let $G$ act on disjoint invariant sets $\Omega,\Lambda$. Suppose $\Omega$ is partitioned into $a\ge1024$ fibers $\Omega_i$ of size $1\le b\le a-2$. The image on fiber indices is $A_a$, even after fixing $\Lambda$ pointwise. Write $D_i$ for the action of the setwise stabilizer of $\Omega_i$ on that fiber, and suppose each $D_i$ has a large alternating series.

There is a normal $G_0\le G$ acting as the direct product of its two projections. On $\Omega$, in suitable fiber coordinates, the projection is $L^a\rtimes A_a$. Its stabilizer of fiber $i$ induces a copy $L_i\trianglelefteq D_i$ of $L$ with
$$
                    [G:G_0]=[D_i:L_i]\le b!.
$$
Generators, the fiber identifications and a right transversal can be found in time polynomial in $b!$ and the explicit permutation input.

**Proof.**

1. **Supported groups.** Work in the projection $P$ on $\Omega$, with kernel $K$ on fiber indices and restriction $\pi_i:P_i\to D_i$ from the stabilizer of fiber $i$. The quotient $D_i/\pi_i(K)$ is a quotient of $A_{a-1}$. Its order is at most $b!<(a-1)!/2$, so simplicity gives $\pi_i(K)=D_i$. Hence $\ker\pi_i$ still induces $A_{a-1}$ on the other fibers.

   For $K_j=K\cap\ker\pi_j$, the normal subgroup $\pi_i(K_j)$ of $D_i$ is independent of $j\ne i$. Indeed $\ker\pi_i$ permutes those indices transitively and acts trivially on fiber $i$.

   Denote the common subgroup by $L_i$. The left-nested commutator of all the $K_j$ for $j\ne i$ is supported on $i$ alone, since each commutator of normal subgroups lies in their intersection. Its projection is $L_i$ by perfection. Conversely, any supported element of $K$ projects into $L_i$.

   More explicitly, for each $j\ne i$ we have $K_j\trianglelefteq K$ and $\pi_i(K_j)=L_i$. Intersecting the alternating series for $D_i$ with $L_i$ shows that $L_i$ is perfect. At each commutator step the $i$-image is therefore $[L_i,L_i]=L_i$. In the $j$-coordinate the commutator is already trivial once $K_j$ has appeared and stays trivial thereafter. This realizes every value in $L_i$ with no action on the other fibers.

2. **A common quotient.** We have $B=\prod_i L_i\le K$ normal in $P$. The projection
   $$
                           E=K/B\longrightarrow D_i/L_i
   $$
   is an isomorphism. For injectivity, cancel the $i$-th value by a supported element of $B$. The result lies in $K_i$, hence takes values in $L_j$ at all other coordinates. Surjectivity was proved above.

   On $E$ every $P_i$ acts by inner automorphisms, by the displayed identification. The $P_i$ generate $P$ since they contain $K$ and their images together contain every three-cycle. The induced action on $E$ is exactly its inner group, already induced by $K$. The group $E$ is centerless by [series](#6_auxiliary/1_forest::def::series). Thus the kernel $P_0$ of that action satisfies
   $$
           P=P_0K,\qquad P_0\cap K=B,\qquad [P:P_0]=|E|.
   $$
   The stabilizer of fiber $i$ in $P_0$ has image $L_i$, again by centerlessness and the presence of $B$. Use elements of $P_0$ carrying the first fiber to the others as identifications. Every fiber transition then belongs to $L=L_1$. The full base $B$ and the image $A_a$ give the asserted wreath product.

   To spell out the coordinate choice, let $r_i\in P_0$ take fiber one to fiber $i$. A transition from $i$ to $j$ made by $g\in P_0$ has coordinate equal to the action of $r_i g r_j^{-1}$ on fiber one. This element fixes that fiber as a set, so its coordinate lies in $L$. Given any desired top permutation, choose one lift and cancel all its local coordinates using $B$. This gives a pure top lift. Together with $B$ it realizes the full wreath product.

3. **Independence from the other letters.** Take $G_0$ to be the preimage of $P_0$ and let $N$ fix $\Lambda$ pointwise in $G$. Both groups induce $A_a$, so $[N,G_0]$ induces $A_a$ as well.

   Its image $M$ on $\Omega$ is normal in $P_0$. Modulo $M$ all the supported copies of $L$ have the same image because $M$ permutes the fibers transitively. These images commute pairwise, so the common image is abelian and perfect, hence trivial. Thus $M$ contains $B$ and equals $P_0$. This realizes $P_0$ with identity on $\Lambda$. Cancelling the first projection now realizes the second independently.

4. **Construction.** Use pointwise stabilizers and projections from [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) and [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) for $K,K_j,D_i,L_i$. Enumerate $D_1$ by the restricted generators of $K$, remembering a lift of each element by a word in those generators. Enumerate $L_1$ and form $D_1/L_1$. Conjugating its lifted representatives by each generator and projecting back computes the action on $E$. Its image has at most $b!$ elements, so an orbit search on the group elements gives a transversal and Schreier generators of the kernel. Transports between the fibers give the identifications. $\blacksquare$

---

## From a forest to simple quotients

<a id="6_auxiliary/1_forest::lem::locate"></a>`lem::locate` << [def::series](#6_auxiliary/1_forest::def::series)

**Lemma (Locating a quotient).**

Suppose $G$ acts on a reduced forest. Then $G$ has a large alternating series. For every surjection $\alpha:G\to S$ onto a nonabelian simple group, some vertex stabilizer maps onto $S$ by $\alpha$ and its restriction factors through the local action. In particular a proper normal subgroup of $G$ makes a nontrivial local action trivial.

**Proof.**

1. **Series.** A forest embeds by its projections in the product of the faithful tree images. For a single root take the kernel $K$ on the children. Its projection to any child subtree is normal in the image of the child stabilizer there. The latter forest is reduced because fixing a descendant already fixes the child. Induction on height and the subdirect product observation in [series](#6_auxiliary/1_forest::def::series) give the property for $K$. The root action is trivial or simple of the required type.

2. **Search.** On disjoint invariant sets one projection suffices for a simple quotient. Otherwise every projection kernel maps onto $S$ and their iterated commutator still maps onto $S$ but lies in their trivial intersection. This reduces a forest to a tree. At its root, if $\alpha(K)=1$, the root works. Otherwise $\alpha(K)=S$.

   Choose a child subtree through which the map on $K$ factors. The kernel on that subtree in the entire child stabilizer has commutators with $K$ in the killed kernel. Its image centralizes $S$ and is trivial. The child stabilizer contains $K$, so we can repeat on its faithful subtree action. The stabilizer found there lifts to the full stabilizer of the selected vertex.

3. **Normal subgroups.** Enlarge a proper normal subgroup to a maximal proper normal subgroup and apply the result to the simple quotient. The nontrivial local action found is simple, so maps isomorphically to the quotient. The original normal subgroup acts trivially on those children whenever it fixes their parent. $\blacksquare$

---

## Keeping the tree during restrictions

<a id="6_auxiliary/1_forest::def::normal"></a>`def::normal` << [def::series](#6_auxiliary/1_forest::def::series)

**Definition (A normalized group).**

Fix a rational constant $0<\delta<1$. A normalized group on $s$ letters is an internal direct product of factors on disjoint domains of at most $\delta s$ letters each, with any unused letters fixed. Each factor has a large alternating series. The empty product is allowed. Normalized input includes the factor domains and generators. We keep the original degree $s$ even for subgroups fixing some letters.

A normalization step from $G$ to $U$ charges $\log[G:U]$ and supplies representatives of every right coset. A supplied cut is a passage to a subgroup given separately by the caller. Its index is free in this accounting. For instance, a necessary condition that all solutions belong to one specified coset only requires one translation.

The internal direct product assertion includes the ability to change one factor while keeping every other domain fixed. Merely knowing the images on disjoint domains would allow a diagonal subgroup. The narrow-fiber argument supplies the stronger independence that the later restrictions use.

---

<a id="6_auxiliary/1_forest::thm::forest"></a>`thm::forest` << [def::normal](#6_auxiliary/1_forest::def::normal), [def::series](#6_auxiliary/1_forest::def::series), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Theorem (Repeated normalization).**

Starting at any $H\le S_s$ on $s\ge1$ letters one can reach a normalized group by subgroup steps. Repeat after any sequence of supplied strict cuts, always starting at the latest subgroup on the same letters. Along a path the sum of all normalization charges is $O_\delta(s)$, including all repetitions. Factor generators, transversals and generator words are computed deterministically in $2^{O_\delta(s)}N^{O(1)}$ bit operations on that path, where $N$ bounds $s$ and the largest supplied generator data.

The factors produced can be chosen as full wreath products $L^a\rtimes A_a$ on fibers of width $b<\sqrt a$, with $a\ge 1024$. A nontrivial normalized group produced with $\delta=1/12$ admits a partition into three independent parts whose numbers of letters lie in $[s/4,s/2]$, using fixed letters as necessary.

**Proof.**

1. **Local operations.** Start with a star on the letters, or a single leaf for $s=1$. We only insert vertices. All internal vertices have at least two children. Treat a vertex and its orbit simultaneously by transporting an invariant choice from a representative. Apply the following rules until the tree is reduced.

   - **Refinement.** If a nontrivial local action is intransitive, group the children into its orbits. For a transitive imprimitive action use a proper nontrivial block system from [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks). Insert a new vertex above each nonsingleton part. This reduces the arity at the old vertex.
   - **Trivialization.** For a primitive local action on $t$ children with $t<1024$ or missing $A_t$, label the children at a representative vertex and transport the labeling to the other vertices in its orbit. Pass to the subgroup preserving this system of labels. For an orbit of $h$ vertices the index is at most $|Q|^h$, where $Q$ is the local group. Indeed all transitions belong to $Q$ in the chosen labelings.

     Only the estimate $\log |Q|\le97t$ is needed. For $t<1024$ use $|Q|\le t!$ and $\log t<10$. Otherwise the order estimate in [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive) gives $|Q|\le4^t$. Thus the charge for the orbit is at most $97ht$. The local action at each of these vertices becomes trivial.
   - **Parity.** For $Q=S_t$ with $t\ge1024$, stabilize only the parity class of each labeling. This costs at most $h$ bits. Reinspect all local actions after every subgroup change.

   There are at most $s-1$ internal vertices since each has at least two children. Every refinement inserts a new vertex. Once the local action at a vertex is trivial, taking subgroups leaves it trivial and the rules never refine that vertex again. Thus the children charged at a trivialization are its final children. Summing their counts gives at most the number of edges, at most $2s-2$.

   For parity, a charge on a fixed child set restricts its image to the alternating group permanently. A further parity charge at the same vertex requires a changed child set and hence a new insertion. There are $O(s)$ initial or newly created vertices and $O(s)$ insertions. These estimates are over the **whole path**, including all supplied cuts.

2. **Aligned top actions.** The first vertices with nontrivial local action below the root, including the root if appropriate, are called top vertices. They are fixed individually, their subtrees are disjoint, and leaves outside them are fixed. The $c$ child subtrees of a top vertex of arity $c$ have equal leaf counts $w$. If $w\ge\sqrt c$, pass to the kernel on the children, costing at most $c\log c$, and restart with the same tree.

   Otherwise choose a top vertex of largest arity $a$ and collect all top actions with the same kernel. They have the same degree since their alternating group orders agree. They can be aligned by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). Take a point stabilizer at the chosen vertex, find its unique fixed point in each other action, and transport this alignment. Equality of kernels can be tested by checking that the first kernel fixes the other child set pointwise, meaning that it fixes each child. Simplicity of the quotient gives equality.

   Write $w_j$ for the child width at each vertex of the class and $b=\sum_j w_j$. If $b\ge\sqrt a$, pass to the kernel on the chosen child set, killing the whole class at a charge at most $a\log a$. Restart the local processing. We price both types of wide step below.

3. **A narrow class.** Assume $b<\sqrt a$. The aligned child subtrees form $a$ fibers of width $b$ on their union $\Omega$. Let $\Lambda$ be the remaining letters. Fixing $\Lambda$ pointwise still induces $A_a$ on the fibers. Indeed the image is normal.

   If it were trivial there would be a surjection from the group on $\Lambda$ onto $A_a$. By [locate](#6_auxiliary/1_forest::lem::locate) this quotient occurs as a local action on $\Lambda$. Every proper descendant below a remaining top of arity $c$ has arity at most its child width, strictly below $\sqrt c\le\sqrt a$. Thus this action occurs at a top fixed by the whole group. Its kernel would coincide with the chosen kernel, contrary to the class definition.

   Indeed the action on $\Lambda$ is generated by the remaining top subtrees and fixed leaves, viewed as a reduced forest. A local action isomorphic to $A_a$ has arity exactly $a$ because the orders of the allowed simple groups increase strictly with degree. At a top vertex the stabilizer is the whole group. Factoring the supposed surjection through that action therefore gives equality of kernels on the original group. A comparison of abstract quotient types alone would leave the kernel undetermined.

   The action $D_i$ of a fiber stabilizer on the forest forming fiber $i$ has the same local actions as the original tree there. Fixing a descendant fixes its top child and thus all the aligned children with that index. By [locate](#6_auxiliary/1_forest::lem::locate) we can apply [narrow](#6_auxiliary/1_forest::lem::narrow).

   If the subgroup obtained is proper, its charge is at most $\log(b!)=O(a)$. Its action in each of the $a$ forests has dropped to a proper normal subgroup of $D_i$. By [locate](#6_auxiliary/1_forest::lem::locate) at least one nontrivial local action becomes trivial in each forest. Charge these distinct vertices once each. All such steps together cost $O(s)$.

   Quantitatively, $\log(b!)\le b\log b\le b^2<a$. The $a$ vertices that pay for a proper change lie in disjoint fiber forests. Each becomes locally trivial and therefore can never be charged for another such change. This explains why a sequence of narrow changes does not multiply an exponential cost at every normalization.

4. **Support control.** In the index-one case the entire action on $\Omega$ is independent. If $ab\le\delta s$, extract that factor and continue on the complement. Within a scan, extracted factors are kept unchanged. Any subgroup change ends the scan and permits a fresh search on the same tree. A scan without changes extracts all factors one by one.

   For $ab>\delta s$ stabilize a subset of $\lfloor a/2\rfloor$ children in the chosen top action, at cost at most $a$. Insert two vertices above the two parts in every aligned copy. The former top has trivial local action. To price this, write $m_v$ for the number of leaves under a current top $v$. The quantity
   $$
                              \sum_{v\ \mathrm{top}} m_v^2/s
   $$
   is at most $s$. It cannot increase when passing to a subgroup or refining the tree. New tops always lie in disjoint subsets of former top domains since a trivial local action never revives. Each split replaces a domain by parts of size at most two thirds of its size. The decrease is at least
   $$
                     \frac{\sum_j(a w_j)^2}{3s}
                         \ge \frac{a\cdot ab}{3s}>\frac{\delta a}{3}.
   $$
   For this estimate the pieces of a former domain of size $m_v$ have total size at most $m_v$ and maximum at most $2m_v/3$. Their squared sizes therefore sum to at most $2m_v^2/3$. Also $\sum_j w_j^2\ge\sum_jw_j=b$ since the widths are positive integers. A supplied cut may further decrease the potential, but cannot increase it. As each split costs at most $a$ bits, summing its decreases gives total cost at most $3s/\delta$.

5. **Wide steps.** For $m>0$ put $h(m)=1+\lfloor\log m\rfloor$ and $W(m)=m-h(m)$, with $W(0)=0$. The inequalities $h(x+y)\le h(x)+h(y)$ and $h(xy)\le h(x)+h(y)$ follow by comparing with $2^{h(x)+h(y)}$ for positive integers. Thus $W$ is nonnegative, nondecreasing and superadditive. The potential
   $$
                  4\sum_{v\ \mathrm{top}} W(m_v)
   $$
   starts at most $4s$ and cannot increase under refinement or a supplied cut. Indeed new top domains inside any old one are disjoint.

   A wide step on a class of arity $a\ge1024$ turns a top of size $a w_j$ into domains contained in its $a$ children, each of size $w_j$. For $a\ge1024$ we have $h(a)\le a/2-1$, by checking the left endpoints of successive binary intervals. Hence
   $$
   \begin{aligned}
        W(a w_j)-aW(w_j)
           &=a h(w_j)-h(a w_j)\\
           &\ge (a-1)h(w_j)-h(a)
            \ \ge\ (a/2)h(w_j).
   \end{aligned}
   $$
   Since $a\le b^2$ and $b=\sum_j w_j$, the potential decreases by at least
   $$
         2a\sum_j h(w_j)\ \ge\ 2a h(b)\ \ge\ a h(a).
   $$
   This pays the entire log index, also for a single top. The integral potential never has to be reset during same-letter restrictions.

6. **Algorithms and output.** Use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to compute stabilizers, induced actions and short generator lists. Test containment of $A_t$ by testing all three-cycles. Orbit search on the labelings, parity classes, subsets or orderings enumerates the cosets in each charged step. In the narrow computation $b!\le 2^{O(a)}$ even when the subgroup does not change. Keep each word as a straight-line circuit of products and inverses, sharing previously computed subexpressions.

   The number of strict subgroup changes is at most $\log(s!)$, and only $O(s)$ vertices can be inserted. A scan involves at most $s$ extractions, using the restrictions of generators to independent supports, extended by the identity. These bounds and the total index charge prove the time estimate. By [locate](#6_auxiliary/1_forest::lem::locate) each extracted factor has the required series.

   In a chain $H_0\ge H_1\ge\cdots\ge H_k$ of charged steps with right transversals $T_i$ for $H_i$ in $H_{i-1}$, expand a representative as $t_k\cdots t_1$, where $t_i\in T_i$. This order follows by writing $h=h_1t_1$ and continuing on $h_1$. The total number of such choices is $\prod_i|T_i|=2^{\sum_i\log|T_i|}$. The bound on the sum of charges is exactly what allows this expansion. A supplied cut starts a new chain but keeps all the tree data used in the charge estimates.

   When $\delta=1/12$ form two groups in succession by adding whole factor domains and fixed singletons until each first reaches $s/4$ letters. For a nontrivial output $s\ge12$, so each part uses at most $s/3$. The remainder lies between $s/3$ and $s/2$. $\blacksquare$

---

<a id="6_auxiliary/1_forest::cor::short"></a>`cor::short` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Corollary (A subgroup generated on short supports).**

The elements of $G\le S_s$ supported on at most $3\sqrt s$ letters generate a normal subgroup of index $2^{O(s)}$. It can be computed with a transversal in $2^{O(s)}N^{O(1)}$ time.

**Proof.**

Apply [forest](#6_auxiliary/1_forest::thm::forest) with $\delta=1/2$ and no supplied cuts. Each extracted factor is generated by single-fiber elements and pure lifts of three-cycles in the resulting coordinates. They move at most $3b\le3\sqrt s$ letters. This gives the index bound. The support condition is invariant under conjugation. Enumerate all candidates and use membership tests, since
$$
   \sum_{j\le\min(s,3\sqrt s)}\binom{s}{j}j!
       \le(s+1)s^{3\sqrt s}=2^{O(s)} .
$$
Use [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) and an orbit search on cosets for the transversal. $\blacksquare$
