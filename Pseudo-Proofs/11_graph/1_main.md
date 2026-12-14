---
namespace: 11_graph/1_main
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/3_services.md
  - ../10_bounds/4_intersection.md
---

# Graph isomorphism and recovery of a witness

Rooted comparisons of connected components use strings on vertices and pairs of incidence flags. We keep the entire stabilizer after each filter so that a final root transporter gives a witness.

## The flag reduction

<a id="11_graph/1_main::thm::flags"></a>`thm::flags` << [1_groups/1_presentations::def::graph_time](../1_groups/1_presentations.md#1_groups/1_presentations::def::graph_time), [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table), [1_groups/1_presentations::def::composition](../1_groups/1_presentations.md#1_groups/1_presentations::def::composition)

**Theorem (Layer and flag reduction).**
Graph isomorphism with a witness reduces deterministically to at most $12n^2$ string stabilizations on explicit actions of groups in $\widehat\Gamma_{\max(5,d)}$. Each call returns generators of the full stabilizer, compressed in the given faithful permutation representation. The instance lengths and the remaining work are polynomial in $n+2$.

**Proof.**

1. **Rooted tests.** Use the layer method of [Luks](../references.md#references::ref::Luks). The case $n=0$ is immediate. For two connected components of equal positive size fix a root in the first and try all roots in the second. Work on the disjoint union, marking the root pair as one set. An automorphism exchanging the roots restricts to an isomorphism of the two components. Conversely, a rooted isomorphism and its inverse give such an automorphism.

   Make two labeled copies even for a comparison of a component with itself. A component isomorphism sends the chosen first root to exactly one of the tried second roots. On the disjoint union a root exchange takes the entire first component to the second by preservation of paths. Its restriction, with the copy labels removed, is the required witness.

   Give each vertex its original degree as a color. At distance zero take the permutations of the two roots preserving color. At each stage keep the full color-preserving automorphism group of the graph induced through a given distance from the root set, preserving that set. Every vertex in the induced graph still has its original distance, by taking a shortest path. The group therefore preserves each old layer.

   Write $X_i$ for the vertices at distance at most $i$ in the two copies. The induction invariant is equality with the full group on $X_i$ just described. The initial two roots have no edge between them, so the degree test gives exactly this group on $X_0$. The distance calculation also implies that an allowed automorphism of $X_{i+1}$ restricts to an allowed one on $X_i$.

2. **New flags.** For every old vertex $a$ take one flag $(a,y)$ for each neighbor $y$ at the next distance. Outside neighbors of old vertices are all at this next distance. Thus the number of flags at $a$ is the original degree minus its present induced degree and is invariant under the old action. Number each set of flags separately. Lift every old generator to preserve these numbers between corresponding sets. Add an independent symmetric group at every vertex on its own flags. This generates all bijections compatible with the old action and the first endpoints.

   In detail, write $F_a$ for the flags at $a$ and $H_i$ for the old group. An extension of $g\in H_i$ must send $F_a$ bijectively to $F_{a^g}$. Matching equal numbers in every fiber gives a specific lift $\widetilde g$. These lifts respect products. Any other choice followed by $\widetilde g^{-1}$ fixes every old vertex and permutes each $F_a$ internally. This proves the generation claim and identifies the kernel as $\prod_{a\in X_i}\operatorname{Sym}(F_a)$.

3. **Equality of endpoints.** Color ordered pairs of flags by equality of their second endpoints and impose string stabilization. Each new vertex occurs in at least one flag. Hence the equivalence classes are exactly the new vertices. Pass to the induced image on the old vertices and these classes. The image respects the incidences between old and new vertices, because a class contains a flag at $a$ exactly when its vertex is adjacent to $a$.

   For example, the two flags $(a,y),(b,y)$ must be sent to flags with a common endpoint. Two different vertices $y_1,y_2$ adjacent separately to the images of $a,b$ could give the right flag counts there. The equality bit of the ordered pair rules out this replacement. Applying the same test to a pair with bit zero prevents distinct new vertices from merging.

4. **Remaining data.** Stabilize the string of new colors on the new vertices and the adjacency string on their ordered pairs. This gives only permitted automorphisms on the enlarged graph. Conversely any such automorphism acts on every flag by mapping its two endpoints, so it lifts before the filters and survives all of them. An empty layer ends the expansion. Scan the final generators for one moving the first root. Such a generator exchanges the two roots because the pair is invariant. If every generator fixes the first root, the entire group fixes it.

   To see both inclusions in the invariant, an element surviving all filters preserves the old induced graph by construction, the crossing edges by the flag classes, and the edges between two new vertices by the last string. These are all possible pairs. It preserves every original degree and the root set. In the reverse direction the restriction to $X_i$ lies in $H_i$ by induction. The endpoint rule for lifting sends each flag to a flag since edges are preserved. It has exactly the prescribed action on the classes. Thus the output image is the entire required group on $X_{i+1}$.

5. **Group class.** The starting group has order at most two. Each extension uses a kernel that is a product of symmetric groups of degrees at most $d$. Each filter restricts to a subgroup and passing to classes takes an image. By [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section) all groups belong to $\widehat\Gamma_{\max(5,d)}$. Keep the faithful vertex or vertex-and-flag representation while using the possibly nonfaithful actions on string domains.

   In particular, when a string action has a kernel, its kernel elements all pass that filter. Computing a stabilizer in its image requires taking the full preimage before testing the next string. Otherwise elements needed for the root exchange could disappear.

6. **Disconnected inputs.** Compare all pairs of components of the same size within and between the graphs. Form classes of isomorphic components and check that their multiplicities in the two inputs agree. If they do, pair within each class and combine the stored isomorphisms. If any multiplicity differs, no isomorphism exists.

   Necessity follows because components are the equivalence classes of path connectivity. For sufficiency, the chosen component maps have pairwise disjoint domains and pairwise disjoint images covering the two vertex sets. No edge joins different components, so their union preserves both adjacency and nonadjacency.

7. **Call count.** Index all component occurrences of both inputs by $i$, with sizes $m_i$ summing to $2n$. For an ordered pair $(i,j)$ of equal sizes, there are $m_j$ root choices. A shortest path has at most $m_i-1$ edges in either copy. Thus each choice has at most $m_i-1$ nonempty extensions and one final check for an empty layer. Each layer needs at most three filters. Unequal sizes require no call. Even including self-comparisons, the number of calls is at most

   $$
       3\sum_{i,j\,:\,m_i=m_j} m_i m_j
       \le 3\left(\sum_i m_i\right)^2
       =12n^2 .
   $$

8. **Size.** There are at most $2n$ vertices and $2n^2$ flags at one time, and the ordered-pair domains have polynomial size. In faithful degree $v$, retain at most $v^2$ generators by [sift](../1_groups/1_presentations.md#1_groups/1_presentations::lem::sift). At the next extension the lifted list grows by at most the square of the number of flags, since the kernel is generated by transpositions within individual flag sets. Compute the induced actions by [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps) and compress again. Thus each list and each action table has size polynomial in $n+2$ independently of the layer number. The total work outside the string filters is polynomial in $n+2$. $\blacksquare$

---

## The graph bound

<a id="11_graph/1_main::thm::main"></a>`thm::main` << [1_groups/1_presentations::def::graph_time](../1_groups/1_presentations.md#1_groups/1_presentations::def::graph_time)

**Theorem (Maximum-degree graph isomorphism).**

There is a uniform deterministic algorithm that, given two simple undirected graphs on $n\ge1$ vertices of maximum degree at most $d$, decides whether they are isomorphic and returns a vertex bijection on every positive instance. Its worst-case bit cost satisfies
$$
                   T(n,d)\le 2^{O(d)}\,n^{O(1)} .
$$
The constants in both exponents are absolute. The graphs need not be connected or regular.

**Proof.**

1. **String tables.** Use [flags](#11_graph/1_main::thm::flags). For a string filter, form the table of [table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table) on its explicit domain. A row transporter is obtained by generator search and its source group is a point stabilizer. Keep it when the colors agree and put an empty entry otherwise. Thus the whole table has polynomial size in $n+2$.

   More explicitly, for the current group $H$ and each position $i$ compute its orbit and one element $z_{ij}$ taking $i$ to each reached $j$. Positions outside the orbit have empty entries even when the colors agree. Inside the orbit the possible elements are exactly $H_i z_{ij}$, where here $H_i$ denotes the point stabilizer. A compatible match preserves every string value, and each string stabilizer element matches all rows. Since the string is compared with itself, the identity matches, so the returned coset is the stabilizer subgroup.

2. **Intersection and witnesses.** Apply [quotient](../10_bounds/4_intersection.md#10_bounds/4_intersection::cor::quotient) with degree parameter $\max(5,d)$. Each table returns the entire stabilizer, so the final root test and component assembly of [flags](#11_graph/1_main::thm::flags) recover an isomorphism whenever one exists. The algorithm can read the degree bound from the two input graphs by taking the larger maximum degree.

3. **Graph parameters.** For a test on $t$ string positions with faithful degree $v$, we have $t=O((n+2)^4)$ and $v=O((n+2)^2)$. Store one compressed point stabilizer for each source position. Each entry then needs one representative or an empty flag. Including the actions of the generators, this takes
   $$
      O\bigl((t(v+1)^3+t^2(v+1)+(v+1)^2(v+t+1))\log(n+2)\bigr)
   $$
   bits, which is $O((n+2)^{10}\log(n+2))$.

   In order, the three terms count $t$ shared lists of at most $v^2$ permutations, at most $t^2$ entries with one permutation each, and at most $v^2$ ambient generators with their actions on both domains. Each point label and each index into these lists uses $O(\log(n+2))$ bits. To obtain the second term one stores the source list once per row and reuses it across the entire row.

   The number of filters and their input lengths have absolute polynomial bounds. In [sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes) we have $F_d=2^{d}$. Using degree five at smaller degrees costs only an absolute factor. Since $n\ge1$, replacing $n+2$ by $n$ changes the polynomial estimate only by another absolute factor. Two empty graphs are handled directly. $\blacksquare$

---

<a id="11_graph/1_main::cor::window"></a>`cor::window` << [1_groups/1_presentations::def::graph_time](../1_groups/1_presentations.md#1_groups/1_presentations::def::graph_time)

**Corollary (Polynomial range).**

For every fixed $c>0$ the algorithm runs in polynomial time on all graphs with $d\le c\log(n+2)$. The algorithm does not need $c$ as input.

**Proof.**

By [main](#11_graph/1_main::thm::main) there are absolute constants $A,B,C>0$ with $T(n,d)\le C2^{Ad}n^B$. In this range $2^{Ad}\le (n+2)^{Ac}$, giving a polynomial of fixed degree for each $c$. The algorithm computes the larger actual maximum degree before making its first group request. $\blacksquare$
