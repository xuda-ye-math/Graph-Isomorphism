---
namespace: 12_graph/1_main
imports:
  - ../1_model/1_target.md
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../11_bounds/4_intersection.md
---

# Graph isomorphism and recovery of a witness

When several old vertices have the same new neighbor, their incidences must move together. A string on ordered pairs of incidences records this equality as well as every new edge.

## Extending a rooted comparison

<a id="12_graph/1_main::def::frontier"></a>`def::frontier` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform)

**Definition (Layers and flags).**
Take disjoint copies of two connected components of the same positive size, one from each graph, with a chosen root in each. Let $R$ be the two-element root set and $X_i$ the vertices at distance at most $i$ from $R$ in the union. Color each vertex by its degree in its original graph. Let $G_i$ be the full color-preserving automorphism group of the graph induced on $X_i$ preserving $R$ as a set. Write
$$
      Y_i=X_{i+1}\setminus X_i,\qquad
      F_i=\{(a,y):a\in X_i,\ y\in Y_i,\ \{a,y\}\in E\}.
$$
Here $E$ is the edge set of the union. For $f=(a,y)$ and $g=(b,z)$ in $F_i$ define
$$
       c_i(f,g)=\bigl([y=z],\ \deg y,\ [\{y,z\}\in E]\bigr).
$$
Brackets denote truth values. The string includes the diagonal $f=g$.

---

<a id="12_graph/1_main::lem::extension"></a>`lem::extension` << [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (One string per new layer).**
Let $\delta$ be the measured maximum degree and $D=\max(5,\delta)$. Given compressed generators of $G_i\in\widehat\Gamma_D$ and $Y_i\ne\varnothing$, one string stabilization in a group in $\widehat\Gamma_D$ and polynomial work give generators of $G_{i+1}\in\widehat\Gamma_D$.

**Proof.**

1. **Lifting the old group.** Every neighbor outside $X_i$ of $a\in X_i$ lies in $Y_i$. Thus the number of flags at $a$ is $\deg a-\deg_{X_i}a$, invariant under $G_i$. Number these flags at each $a$ and lift the generators of $G_i$ by preserving the numbers. Adjoin generators of an independent symmetric group on the flags at each $a$.

   The resulting group $W$ on $X_i\sqcup F_i$ consists of all bijections inducing a member of $G_i$ on $X_i$ and respecting first endpoints. Indeed the kernel on $X_i$ is precisely the independent product. Each of its factors has degree at most $\delta$, so [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) gives $W\in\widehat\Gamma_D$.

2. **Reading the string stabilizer.** Let $S$ be the stabilizer of $c_i$ in $W$ acting on $F_i^2$. Each $y\in Y_i$ occurs in a flag by a shortest path to $R$. The first coordinate identifies the classes of flags with common endpoint $y$, so $S$ induces a permutation of $Y_i$. The second coordinate on the diagonal gives all new vertex colors. The third gives all edges and nonedges within $Y_i$. Crossing edges are exactly the flags, with the first endpoint already respected by $W$. Together with the old action this gives a homomorphism $S\to G_{i+1}$.

3. **All extensions occur.** Within $X_{i+1}$ each vertex still has its original distance from $R$, since a shortest path stays inside. Every member of $G_{i+1}$ therefore restricts to $G_i$ and acts on the flags by both endpoints. This action is in $W$ and preserves all three entries of $c_i$. It maps back to the given member.

   Conversely, a flag in a simple graph is determined by its endpoints. Lifting the induced permutation of $X_{i+1}$ therefore recovers the original element of $S$ on $X_i\sqcup F_i$. The two maps are inverse, so $S\simeq G_{i+1}$. In particular $G_{i+1}$ belongs to the required class by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Compress the image generators by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). All domains used here have polynomial size. $\blacksquare$

---

<a id="12_graph/1_main::thm::flags"></a>`thm::flags` << [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Theorem (Layer and flag reduction).**
Write $\kappa(G)$ for the number of connected components of the first graph, including isolated vertices. Graph isomorphism with a witness reduces deterministically to at most $n(n-\kappa(G))\le n^2$ string stabilizations in groups in $\widehat\Gamma_D$. Each call returns compressed generators of the full stabilizer in the given faithful representation. The instance lengths and the remaining work are polynomial in $n+2$.

**Proof.**

Use the layer method of [Luks](../references.md#references::ref::Luks). The two roots have no edge between them. Take $G_0$ to be the subgroup of the two-point symmetric group preserving their colors. Apply [extension](#12_graph/1_main::lem::extension) until the next layer is empty. For components of size $m$ the final distance is at most $m-1$. A generator exchanging the roots now gives a rooted isomorphism by restriction, since paths from the first root map onto the other component. If all generators fix the roots individually then every element fixes them. Conversely a rooted isomorphism together with its inverse is an element exchanging the roots. This also handles $m=1$ without a call.

Take the first remaining source component and fix one root. In vertex order try the roots in the remaining target components of its size. Reject if every test fails. On success save the bijection and remove the two components. Removing any matching pair subtracts one from the multiplicity of the same connected isomorphism type on each side, so it preserves the existence of a matching on what remains. After all components are matched the disjoint union of the saved bijections preserves adjacency in both directions. The empty pair gives the empty bijection.

Each source component $C$ is considered at most once, against at most $n$ target roots. A rooted trial uses at most $|C|-1$ calls since radius zero needs no stabilization. Summing over the source components gives
$$
       \sum_C n(|C|-1)=n\bigl(n-\kappa(G)\bigr)\le n^2 .
$$

Each call uses at most $2n$ old vertices and $O((n+2)^2)$ flags, and hence at most $O((n+2)^4)$ string positions. Compression after every call bounds all preparation and recovery costs by a fixed polynomial. $\blacksquare$

---

## Closing the computation

<a id="12_graph/1_main::lem::service"></a>`lem::service` << [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (A flag stabilizer from a compatible table).**
Every question in [flags](#12_graph/1_main::thm::flags) can be answered in $2^{O(D)}(n+2)^{O(1)}$ bit operations.

**Proof.**

For the current group $W$ on $v$ faithful points, compute the orbits on the $t$ string positions. For each source position $i$ compute the stabilizer $W_i$ and, for each reachable $j$, an element $z_{ij}$ taking $i$ to $j$. Put $W_i z_{ij}$ in the table if the colors agree and put an empty entry for all other pairs. This is the string case of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). It is a table in $W$ itself. In particular the kernel on the positions belongs to the solution subgroup, even when the position action is unfaithful.

By [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift), store at most $(v+1)^2$ generators per row and use one representative per nonempty entry. The row lists, entries and ambient generators with their actions together require at most
$$
 O\bigl((t(v+1)^3+t^2(v+1)+(v+1)^2(v+t+1))\log(n+2)\bigr)
$$
bits. Here $v=O((n+2)^2)$ and $t=O((n+2)^4)$, so this is $O((n+2)^{10}\log(n+2))$. Even expanding shared row lists takes polynomial time. Apply [quotient](../11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient) with parameter $D$. Since the identity is a solution, the returned coset is the stabilizer subgroup. Its source generators are exactly the data needed in [extension](#12_graph/1_main::lem::extension). $\blacksquare$

---

<a id="12_graph/1_main::thm::main"></a>`thm::main` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time)

**Theorem (Maximum-degree graph isomorphism).**
There are a single deterministic algorithm and absolute natural constants $C>0,a,b$ such that for all $n,d\ge0$ and all simple undirected graphs of order $n$ and maximum degree at most $d$, the algorithm decides isomorphism and returns a vertex bijection on each positive instance within
$$
                    T(n,d)\le C\,2^{ad}(n+2)^b .
$$
In particular $T(n,d)=2^{O(d)}n^{O(1)}$ for $n\ge1$. Connectivity and regularity are unrestricted.

**Proof.**

Read both lists, compute $\delta$ and use $D=\max(5,\delta)$ throughout the calculation. The algorithm in [flags](#12_graph/1_main::thm::flags) is correct for every choice of generators of the full stabilizers. Install [service](#12_graph/1_main::lem::service) at its questions. By [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) the cost on working labels is bounded by a fixed polynomial in $n+2$ plus $n^2$ times $2^{O(D)}(n+2)^{O(1)}$.

All questions are now resolved. Apply [realization](../1_model/2_machine.md#1_model/2_machine::lem::realization) once to this entire calculation. Raising its bound to a fixed power preserves the same form. By [padding](../1_model/1_target.md#1_model/1_target::lem::padding) restoring the input labels, writing the witness or the failure bit and replacing $D$ by the promised $d$ give the displayed inequality. All constants and the program are fixed before $n,d$ and the input rows are given. $\blacksquare$

---

<a id="12_graph/1_main::cor::window"></a>`cor::window` << [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time)

**Corollary (Polynomial range).**
For every fixed $c>0$ the algorithm runs in polynomial time on all graphs with $d\le c\log(n+2)$. The algorithm does not need $c$ as input.

**Proof.**

By [main](#12_graph/1_main::thm::main), $2^{ad}\le(n+2)^{ac}$ in this range, so the total cost is at most $C(n+2)^{b+ac}$. $\blacksquare$
