---
namespace: 12_graph/1_main
imports:
  - ../1_model/1_target.md
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../5_positions/4_ordinary.md
  - ../7_vectors/5_entries.md
  - ../7_vectors/6_affine.md
  - ../11_bounds/2_reduction.md
  - ../11_bounds/3_small.md
  - ../11_bounds/4_intersection.md
---

# Graph isomorphism and recovery of both automorphism groups

When several old vertices have the same new neighbor, their incidences must move together. A string on ordered pairs of incidences records this equality as well as every new edge.

## Extending a rooted comparison

<a id="12_graph/1_main::def::frontier"></a>`def::frontier` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform)

**Definition (Layers and flags).**
Take disjoint copies of two connected components of the same positive size, with a chosen root in each. They can come from either graph or be two copies of a single component. Let $R$ be the two-element root set and $X_i$ the vertices at distance at most $i$ from $R$ in the union. Color each vertex by its degree in its original graph. Let $G_i$ be the full color-preserving automorphism group of the graph induced on $X_i$ preserving $R$ as a set. Write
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

<a id="12_graph/1_main::lem::filters"></a>`lem::filters` << [def::frontier](#12_graph/1_main::def::frontier)

**Lemma (Successive tests on the same frontier).**
Stabilizing the three coordinates of $c_i$ successively gives exactly the group of [extension](#12_graph/1_main::lem::extension). After the first test the last two may be performed on the new vertices and their pairs.

**Proof.**
The equality coordinate partitions the flags by their second endpoints. Every new vertex is the endpoint of at least one flag, by a shortest path to a root. The stabilizer therefore acts on $Y_i$. The degree coordinate is the pullback of the degree on $Y_i$ and the last coordinate pulls back from $Y_i^2$.

For each test take the full preimage of the stabilizer under the current action, retaining the kernel. The final subgroup is the intersection of the three coordinate stabilizers, hence the stabilizer of the tuple. This asserts equality of groups and allows different generating lists. An empty frontier needs no test. $\blacksquare$

---

<a id="12_graph/1_main::lem::root"></a>`lem::root` << [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Lemma (Rooted trials).**
A trial on two rooted connected components of the same order $m\ge1$ returns a rooted isomorphism or certifies that there is none. On two copies of the same component $C$ with the same root $x$ it also gives generators for $\operatorname{Aut}(C)_x$. This takes at most $m-1$ string stabilizations in groups in $\widehat\Gamma_D$ and polynomial additional work.

**Proof.**

Use the layer method of [Luks](../references.md#references::ref::Luks). At radius zero the two roots are nonadjacent. Use the color-preserving subgroup of their symmetric group, which belongs to $\widehat\Gamma_D$. Apply [extension](#12_graph/1_main::lem::extension) to the last nonempty layer. The radius is at most $m-1$. Retain the full final group $L$ with generators. Any element exchanging the roots takes paths from the first root to paths from the second and hence restricts to the desired map. Conversely the map together with its inverse exchanges the rooted copies and preserves degrees. Such a swap exists if and only if some generator swaps the roots.

On equal copies compute the **pointwise** stabilizer of the two roots in $L$ by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). Restrict this subgroup to the first component. All its restrictions belong to $\operatorname{Aut}(C)_x$. Every member of $\operatorname{Aut}(C)_x$ extends by the identity on the other copy, so the restricted generators generate exactly this group. Simply ignoring generators that swap the roots could lose products of two swaps. No stabilization is needed for $m=1$. $\blacksquare$

---

<a id="12_graph/1_main::lem::connected"></a>`lem::connected` << [def::frontier](#12_graph/1_main::def::frontier), [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance)

**Lemma (Changing the image of one root).**
In a connected component $C$, fix $x\in C$. Trials on the two copies with roots $x,y$ for all $y\in C$ give the full automorphism group on $C$ by generators.

**Proof.**

Use [root](#12_graph/1_main::lem::root), retaining the stabilizer from $y=x$. Successful trials are precisely those for $y$ in the orbit of $x$. For each such $y$ take one returned map $g_y$, with $g_x=1$. Each is an automorphism after identifying the copies. Conversely if $\alpha\in\operatorname{Aut}(C)$, then $y=x^\alpha$ occurs and $\alpha g_y^{-1}$ fixes $x$. This expresses every automorphism as a stabilizer element followed by one of the retained maps. No transitivity assumption is needed. $\blacksquare$

---

<a id="12_graph/1_main::lem::copies"></a>`lem::copies` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance)

**Lemma (Components of one isomorphism type).**
Let $C_1,\ldots,C_k$ be all the components of one type in a graph. Given a representative $C$, maps $\tau_i:C\to C_i$ and generators of $\operatorname{Aut}(C)$, one can generate the full group on their union using polynomial work in the explicit data. The representative need not belong to this graph.

**Proof.**

A graph automorphism permutes the components of each type. Its kernel on the component set consists of arbitrary independent internal automorphisms. For each generator $a$ on $C$ put $\tau_i^{-1}a\tau_i$ on $C_i$ and the identity off it. These give the whole kernel for this type. For each successive pair $i,i+1$, use $\tau_i^{-1}\tau_{i+1}$ from the first copy to the second and the inverse in the other direction, fixing the rest. This preserves adjacency and realizes the adjacent transposition.

The image on the $k$ components is therefore $S_k$. Given any automorphism on the union, multiply it by the inverse of a word in the exchanges with the same component permutation. The product lies in the generated kernel. This proves generation, including $k=1$. For isolated vertices the exchanges alone suffice. For example, on $k$ copies the group has order $|\operatorname{Aut}(C)|^k k!$ even though the construction uses only a list of generators. $\blacksquare$

---

<a id="12_graph/1_main::thm::flags"></a>`thm::flags` << [def::frontier](#12_graph/1_main::def::frontier), [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Theorem (Layer and flag reduction).**
Let $\kappa(X)$ count all components of $X$, including isolated vertices. The full answer of [instance](../1_model/1_target.md#1_model/1_target::def::instance) reduces deterministically to at most
$$
                  2n(2n-\kappa(G)-\kappa(H))\le 4n^2
$$
string stabilizations in groups in $\widehat\Gamma_D$. Each call returns compressed generators of the full stabilizer in the given faithful representation. All input lengths to these calls and the remaining work are polynomial in $n+2$.

**Proof.**

1. **A shared classification.** Process the components on both sides, keeping their graph of origin. Choose the first unclassified component $C$ and fix its first vertex $x$. Perform the self trials of [connected](#12_graph/1_main::lem::connected). Against every other unclassified component of the same size try all target roots in vertex order up to the first success of [root](#12_graph/1_main::lem::root). Success is equivalent to isomorphism since the image of $x$ must be some target vertex. Record one such $\tau_i$ for each match and take the identity for $C$ itself. Mark this entire type classified. Continue until both lists are exhausted.

2. **Generating the two groups.** For each type apply [copies](#12_graph/1_main::lem::copies) separately on each side where it occurs. Extend each permutation by the identity off its type. Automorphisms preserve type and choices on different types are independent, so these lists generate the full groups. Compress by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). Only the groups of the rooted trials have to satisfy the composition condition. The unrooted groups, which may permute arbitrarily many isolated vertices, are never used as inputs to those trials.

3. **Comparing the sides.** Unequal multiplicities for any type preclude a bijection preserving edges and nonedges. The group lists are still returned. Otherwise pair the copies of each type in order. The disjoint union of $\tau_i^{-1}\tau_j$ for each source copy $i$ and target copy $j$ gives an isomorphism $\sigma$. The empty union gives the empty bijection. In the positive case
   $$
       \operatorname{Iso}(G,H)=\operatorname{Aut}(G)\sigma
                         =\sigma\operatorname{Aut}(H).
   $$
   Indeed for another isomorphism $z$, the two maps $z\sigma^{-1}$ and $\sigma^{-1}z$ preserve the respective graphs. Conversely composition on either side with such an automorphism preserves the isomorphism condition.

4. **Cost.** For each representative $C$ there are at most $2n$ target roots including the self trials. The equal-root trial already gives the stabilizer. If $\mathcal R$ denotes the chosen representatives, the total call count is at most
   $$
       \sum_{C\in\mathcal R}2n(|C|-1)
           \le 2n\bigl(2n-\kappa(G)-\kappa(H)\bigr),
   $$
   by summing over all components on both sides. Each call uses at most $2n$ old vertices, $O((n+2)^2)$ flags and $O((n+2)^4)$ string positions. The number of trials, including those of zero cost in string calls, is polynomial. Restriction, composition and compression after each trial therefore have polynomial total cost. $\blacksquare$

---

<a id="12_graph/1_main::rem::successive"></a>`rem::successive` << [def::frontier](#12_graph/1_main::def::frontier)

**Remark (Alternative controller).**
A version of the procedure that uses [filters](#12_graph/1_main::lem::filters) in each trial makes at most $12n^2$ tests. Both counts are polynomial. We use the one-string version of [flags](#12_graph/1_main::thm::flags) below.

---

## Closing the computation

<a id="12_graph/1_main::lem::service"></a>`lem::service` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (A flag stabilizer from a compatible table).**
Given an implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), every question in [flags](#12_graph/1_main::thm::flags) can be answered in $2^{O(r_D^2+\mathsf F(D))}(n+2)^{O(1)}$ bit operations.

**Proof.**

For the current group $W$ on $v$ faithful points, compute the orbits on the $t$ string positions. For each source position $i$ compute the stabilizer $W_i$ and, for each reachable $j$, an element $z_{ij}$ taking $i$ to $j$. Put $W_i z_{ij}$ in the table if the colors agree and put an empty entry for all other pairs. This is the string case of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). It is a table in $W$ itself. In particular the kernel on the positions belongs to the solution subgroup, even when the position action is unfaithful.

By [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift), store at most $(v+1)^2$ generators per row and use one representative per nonempty entry. The row lists, entries and ambient generators with their actions together require at most
$$
 O\bigl((t(v+1)^3+t^2(v+1)+(v+1)^2(v+t+1))\log(n+2)\bigr)
$$
bits. Here $v=O((n+2)^2)$ and $t=O((n+2)^4)$, so this is $O((n+2)^{10}\log(n+2))$. Even expanding shared row lists takes polynomial time. Apply [quotient](../11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient) with parameter $D$. Since the identity is a solution, the returned coset is the stabilizer subgroup. Its source generators are exactly the data needed in [extension](#12_graph/1_main::lem::extension). $\blacksquare$

---

<a id="12_graph/1_main::thm::transfer"></a>`thm::transfer` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle)

**Theorem (From ordinary transport to graphs).**
Given a fixed deterministic implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) with exponent $\mathsf F$, a single program on graph words returns the full answer of [instance](../1_model/1_target.md#1_model/1_target::def::instance). With measured degree $\delta$ and $D=\max(5,\delta)$ its charged time is
$$
                         2^{O(r_D^2+\mathsf F(D))}(n+2)^{O(1)} .
$$

**Proof.**
Read both adjacency lists, validate the words and use the working labels of [padding](../1_model/1_target.md#1_model/1_target::lem::padding). All later choices, including $D$, are computed from these words. Use [flags](#12_graph/1_main::thm::flags) and substitute [service](#12_graph/1_main::lem::service) for every question, including those in unsuccessful rooted trials. Its input size includes $D\le n+5$. The count is at most $4n^2$ and all returned lists are compressed. Thus [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) gives the displayed estimate, including the cost of combining the component maps.

Write the decision bit, the vertex bijection if present and both compressed generator lists on the original labels. By [padding](../1_model/1_target.md#1_model/1_target::lem::padding) the input and output lengths are polynomial. All group, field and search computations now run on explicit data with every request resolved. Apply [realization](../1_model/2_machine.md#1_model/2_machine::lem::realization) once to the complete execution. Its fixed polynomial overhead preserves the displayed bound. $\blacksquare$

---

## The enumeration bound

<a id="12_graph/1_main::thm::first"></a>`thm::first` << [1_model/1_target::as::classification](../1_model/1_target.md#1_model/1_target::as::classification), [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::rate](../1_model/1_target.md#1_model/1_target::def::rate), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Theorem (Fixed-parameter tractability by enumeration).**
Assume [classification](../1_model/1_target.md#1_model/1_target::as::classification). One deterministic program returns a decision, an isomorphism on success and generators of both full automorphism groups on either outcome. For absolute natural numbers $a,b$, its worst charged bit cost satisfies
$$
             T(n,d)\le 2^{a d\lceil\log(d+2)\rceil}(n+2)^b
                         \qquad(n,d\ge0).
$$
The same program and constants work for all presentations, even when the promised upper bound exceeds the measured degree. All input and output bits are charged.

**Proof.**

1. **Choose one algorithm.** Obtain $D=\max(5,\delta)$ from the two words. In [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes) choose $\mathsf F(D)=D\log(D+2)$ and $\nu=3$. Use [cubic_strings](../2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings) on short permutation domains, with stabilizers and full kernel lifts. By [enumeration_price](../2_groups/3_services.md#2_groups/3_services::lem::enumeration_price) a test on the square of such a domain takes $2^{O(\mathsf E(D))}N^{O(1)}$ work. These tests finish inside the invoking calculation.

2. **Supply the ordinary routine.** Use [elementary_span](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span) in [enumeration](../7_vectors/5_entries.md#7_vectors/5_entries::cor::enumeration). The required permutation source is supplied by [origin](../11_bounds/2_reduction.md#11_bounds/2_reduction::prop::origin) in the structural pass and by the two-copy section of [small](../11_bounds/3_small.md#11_bounds/3_small::thm::small) in the direct calculation. The source belongs to the original module. No origin for its fourth tensor power is assumed.

   The local calculation in [entries](../7_vectors/5_entries.md#7_vectors/5_entries::prop::entries) returns a single compressed coset or an empty answer. The table count of [ordinary](../7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary) is therefore independent of the number of permutations tested inside a batch.

3. **Sum over visits before charging the degree.** In [faithful](../11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful), a recursive child of a node on $s$ points has degree $v$ with $v^4\le s^3$. Rejected proposals are solved locally. The number of visits is polynomial in the initial degree with an absolute exponent. Multiplying this count by the maximum local charge and applying [transfer](#12_graph/1_main::thm::transfer) gives
   $$
   \begin{aligned}
        |w|+c+|y|
           &\le 2^{O(r_D^2+D\log(D+2))}(n+2)^{O(1)}\\
           &\le C\,2^{a\mathsf E(D)}(n+2)^{b_0}.
   \end{aligned}
   $$
   In the second line use [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb) and round the absolute constants up to natural numbers with $C\ge1$. The two group lists are already included in this calculation. It still constructs both when component multiplicities differ.

4. **Remove the working degree.** For $\delta\le d$, [padding](../1_model/1_target.md#1_model/1_target::lem::padding) gives $\mathsf E(D)\le15+\mathsf E(d)$. Take $b=b_0+15a+\lceil\log C\rceil$ by [normalize](../1_model/2_machine.md#1_model/2_machine::lem::normalize). This choice is made once. In particular $d=0$ needs no division by a logarithm, and the empty graph pair returns the empty permutation and two empty lists. $\blacksquare$

---

<a id="12_graph/1_main::thm::enumeration_witness"></a>`thm::enumeration_witness` << [1_model/1_target::as::classification](../1_model/1_target.md#1_model/1_target::as::classification), [1_model/1_target::def::rate](../1_model/1_target.md#1_model/1_target::def::rate), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [1_model/1_target::def::witness](../1_model/1_target.md#1_model/1_target::def::witness), [1_model/2_machine::def::machine](../1_model/2_machine.md#1_model/2_machine::def::machine)

**Theorem (Decision and witness by enumeration).**
Assume that every finite simple group is covered by the nine alternatives of [classification](../1_model/1_target.md#1_model/1_target::as::classification). Then one can choose a deterministic bit program $P$ and absolute natural numbers $a,b$ that satisfy **both** formulations of [witness](../1_model/1_target.md#1_model/1_target::def::witness). For every pair of order $n$ and maximum degree at most $d$, with arbitrary order inside each row, the exact answer satisfies
$$
             |w|+c+|y|\le B^{\mathsf E}_{a,b}(n,d)
               =2^{a d\lceil\log(d+2)\rceil}(n+2)^b .
$$
Only $w$ is supplied to $P$. A degree bound, an interpreter limit and a classification witness are never part of the input.

**Proof.**
Use the rooted trials and the comparison of component types from [flags](#12_graph/1_main::thm::flags), with the programs and the charges in [first](#12_graph/1_main::thm::first). A [rooted trial](#12_graph/1_main::lem::root) still needs its stabilizers for extending the current isomorphism. Once the components have been matched, however, the witness uses only the chosen maps between copies. In particular, computing exchanges of isomorphic copies and generators for the two full automorphism groups can be omitted.

If some type occurs with different multiplicities on the two sides, output the single bit $0$. This is correct because an isomorphism must permute components of the same type.

Otherwise pair the copies in order. On a source copy $i$ paired with a target copy $j$, use $\tau_i^{-1}\tau_j$ in right-action order, where each $\tau$ maps the representative of the type to the specified copy. The domains partition the source, the images partition the target and there are no edges between components. The union is therefore a permutation preserving adjacency in both directions. Write $1$ followed by its code on the original labels and halt. For the empty pair this gives the word $10$.

These trials form a subset of the calls already charged in [first](#12_graph/1_main::thm::first). The extra work of assembling and writing the witness is polynomial in $n+2$. Absorb its cost by [normalize](../1_model/2_machine.md#1_model/2_machine::lem::normalize) before fixing $a,b$.

For any presentation, its maximum row length $\delta$ is a valid degree bound, including $\delta=0$. Applying the bound with $d=\delta$ and using [rows](../1_model/2_machine.md#1_model/2_machine::lem::rows) gives the required interpreter run. Conversely, monotonicity gives the same charge bound for every $d\ge\delta$. The program and exponents have stayed fixed throughout.

The [rate](../1_model/1_target.md#1_model/1_target::def::rate) estimate gives $2^{O(d\log(d+2))}(n+2)^{O(1)}$, with a positive primitive recursive degree factor. $\blacksquare$

**Relation to the complete answer.** The stronger output guarantee remains in [first](#12_graph/1_main::thm::first). One may also obtain a witness program by [projecting](../1_model/2_machine.md#1_model/2_machine::lem::project) the [complete answer](../1_model/1_target.md#1_model/1_target::def::uniform). Taking the larger degree coefficient $a$ and the larger order exponent $b$ gives a common bound for these two fixed programs. The two output words have different lengths, so the witness decoder must receive exactly the shorter word.

---

## A linear exponent in the maximum degree

<a id="12_graph/1_main::thm::linear"></a>`thm::linear` << [1_model/1_target::as::classification](../1_model/1_target.md#1_model/1_target::as::classification), [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::rate](../1_model/1_target.md#1_model/1_target::def::rate), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Theorem (Single-exponential time with both automorphism groups).**
Assume [classification](../1_model/1_target.md#1_model/1_target::as::classification). One deterministic program gives the [complete answer](../1_model/1_target.md#1_model/1_target::def::uniform) for $g=\mathsf L$. It returns a decision and, on success, an isomorphism. On either outcome it also returns generators of both full automorphism groups. For absolute natural numbers $a,b$ its total charged cost is at most
$$
        B^{\mathsf L}_{a,b}(n,d)=2^{ad}(n+2)^b\qquad(n,d\ge0).
$$

**Proof.**
Let $\delta$ be the maximum row length, $D=\max(5,\delta)$ and $N$ the local size bound in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Use $\mathsf F(D)=D$. The [cubic string solver](../2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings) suffices on the short domains. The [short-domain estimate](../2_groups/3_services.md#2_groups/3_services::lem::short_price) also permits any fixed logarithmic power on those domains. The tests recover full cosets and charge the cost of lifting the kernels. They do not enumerate an unrestricted group on $D$ letters.

Supply ordinary transport by the [linear specialization](../7_vectors/5_entries.md#7_vectors/5_entries::cor::linear), with the source from [origin](../11_bounds/2_reduction.md#11_bounds/2_reduction::prop::origin) or the two-copy construction of [small](../11_bounds/3_small.md#11_bounds/3_small::thm::small). The [homogeneous line test](../7_vectors/6_affine.md#7_vectors/6_affine::lem::homogeneous) is available for natural affine entries. Local attempts end with a single coset or the empty answer. The count of recursive children in [faithful](../11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) therefore still uses the original table and row counts. Failed or rejected proposals contribute to local work.

By [transfer](#12_graph/1_main::thm::transfer) and [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb), the full input, execution and reply cost at most
$$
  2^{O(r_D^2+D)}(n+2)^{O(1)}
       \le C\,2^{aD}(n+2)^{b_0}
       \le 2^{ad}(n+2)^{b_0+5a+\lceil\log C\rceil}.
$$
Here $C\ge1,a,b_0$ are absolute integers. The final inequality uses $D\le d+5$ by [padding](../1_model/1_target.md#1_model/1_target::lem::padding) and $n+2\ge2$ as in [normalize](../1_model/2_machine.md#1_model/2_machine::lem::normalize). Both generator lists are included even if the component multiplicities disagree. $\blacksquare$

---

<a id="12_graph/1_main::thm::main"></a>`thm::main` << [1_model/1_target::as::classification](../1_model/1_target.md#1_model/1_target::as::classification), [1_model/1_target::def::rate](../1_model/1_target.md#1_model/1_target::def::rate), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [1_model/1_target::def::witness](../1_model/1_target.md#1_model/1_target::def::witness), [1_model/2_machine::def::machine](../1_model/2_machine.md#1_model/2_machine::def::machine)

**Theorem (Conditional single-exponential decision and witness bound).**
Assume that every finite simple group satisfies the nine-way covering assertion [classification](../1_model/1_target.md#1_model/1_target::as::classification). There exist a single finite deterministic bit program $P$ and absolute natural numbers $a,b$ satisfying both formulations of [witness](../1_model/1_target.md#1_model/1_target::def::witness) with $g=\mathsf L$. For every encoded pair of order $n$ of maximum degree at most $d$, the program halts and its charge satisfies
$$
            |w|+c+|y|\le 2^{ad}(n+2)^b .
$$
For every pair of valid row presentations the interpreter run at limit $2^{a\delta}(n+2)^b$ succeeds with the same charge bound at the measured degree $\delta$. Neither degree nor the limit nor any classification data are additional inputs.

**Proof.**
Apply [projection](../1_model/2_machine.md#1_model/2_machine::lem::project) to the [complete program](#12_graph/1_main::thm::linear). The resulting output is exactly $0$ on failure and exactly $1$ followed by the code of an isomorphism on success. In particular the empty graph pair gives $10$. The polynomial cost of projection is included before fixing $a,b$ by [normalize](../1_model/2_machine.md#1_model/2_machine::lem::normalize).

For arbitrary rows apply the encoded-pair assertion at $d=\delta$. The interpreter fuel suffices by [rows](../1_model/2_machine.md#1_model/2_machine::lem::rows), since each transition has positive charge. Conversely $\delta\le d$ and monotonicity of [rate](../1_model/1_target.md#1_model/1_target::def::rate) give the promised bound for the same run. At $d=0$ the degree factor is exactly one. $\blacksquare$
