---
namespace: 12_graph/1_main
imports:
  - ../1_model/1_target.md
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../5_positions/4_ordinary.md
  - ../6_auxiliary/18_algorithm.md
  - ../7_vectors/5_entries.md
  - ../10_abelian/1_projections.md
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

<a id="12_graph/1_main::lem::root"></a>`lem::root` << [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Lemma (Rooted trials).**
A trial on two rooted connected components of the same order $m\ge1$ returns a rooted isomorphism or certifies that there is none. On two copies of the same component $C$ with the same root $x$ it also gives generators for $\operatorname{Aut}(C)_x$. This takes at most $m-1$ string stabilizations in groups in $\widehat\Gamma_D$ and polynomial additional work.

**Proof.**

Use the layer method of [Luks](../references.md#references::ref::Luks). At radius zero the two roots are nonadjacent. Use the color-preserving subgroup of their symmetric group, which belongs to $\widehat\Gamma_D$. Apply [extension](#12_graph/1_main::lem::extension) successively for every $i$ with $Y_i\ne\varnothing$. The radius is at most $m-1$. Retain the full final group $L$ with generators. Any element exchanging the roots takes paths from the first root to paths from the second and hence restricts to the desired map. Conversely the map together with its inverse exchanges the rooted copies and preserves degrees. Such a swap exists if and only if some generator swaps the roots.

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
Let $C_1,\ldots,C_k$ be all the components of one type in a graph. Given a representative $C$, graph isomorphisms $\tau_i:C\to C_i$ and generators of $\operatorname{Aut}(C)$, one can generate the full group on their union using polynomial work in the explicit data. The representative need not belong to this graph.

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

## Closing the computation

<a id="12_graph/1_main::lem::service"></a>`lem::service` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [def::frontier](#12_graph/1_main::def::frontier), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (A flag stabilizer from a compatible table).**
Given an implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), each request in [flags](#12_graph/1_main::thm::flags) returns generators of the full stabilizer on the old vertices and flags in $2^{O(\mathsf F(D))}(n+2)^{O(1)}$ charged operations.

**Proof.**

For the current group $W$ on $v$ faithful points, compute the orbits on the $t$ string positions. For each source position $i$ compute the stabilizer $W_i$ and, for each reachable $j$, an element $z_{ij}$ taking $i$ to $j$. Put $W_i z_{ij}$ in the table if the colors agree and put an empty entry for all other pairs. This is the string case of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). It is a table in $W$ itself. In particular the kernel on the positions belongs to the solution subgroup, even when the position action is unfaithful.

By [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift), store at most $(v+1)^2$ generators per row and use one representative per nonempty entry. The row lists, entries and ambient generators with their actions together require at most
$$
 O\bigl((t(v+1)^3+t^2(v+1)+(v+1)^2(v+t+1))\log(n+2)\bigr)
$$
bits. Here $v=O((n+2)^2)$ and $t=O((n+2)^4)$, giving $O((n+2)^{10}\log(n+2))$ bits. Expanding shared row lists still takes polynomial time. The group $W$ belongs to $\widehat\Gamma_D$ by [extension](#12_graph/1_main::lem::extension). Apply [quotient](../11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient) with trivial denominator and $D\le n+5$. The identity solves the table, so the returned coset is the stabilizer subgroup itself. $\blacksquare$

---

<a id="12_graph/1_main::thm::transfer"></a>`thm::transfer` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle)

**Theorem (From ordinary transport to graphs).**
Given a fixed deterministic implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) with exponent $\mathsf F$, a single program on graph words returns the full answer of [instance](../1_model/1_target.md#1_model/1_target::def::instance). With measured degree $\delta$ and $D=\max(5,\delta)$ its bit cost is
$$
                         2^{O(r_D^2+\mathsf F(D))}(n+2)^{O(1)} .
$$

**Proof.**
By [padding](../1_model/1_target.md#1_model/1_target::lem::padding) the input determines $D$ and the working labels. Use this same $D$ for every table in [service](#12_graph/1_main::lem::service). The at most $4n^2$ requests of [flags](#12_graph/1_main::thm::flags) include failed comparisons. By [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) their costs add, giving $2^{O(\mathsf F(D))}(n+2)^{O(1)}$ including recovery of both compressed group lists on either outcome.

Apply [realization](../1_model/2_machine.md#1_model/2_machine::lem::realization) once to the complete calculation. Its fixed polynomial overhead multiplies the exponent by at most a constant. For the three choices in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes) the degree factor also has a nondecreasing integer majorant of the same order in the exponent. $\blacksquare$

---

## Three applications of the transfer

The first two applications retain exactly the same coordinate groups. Only the comparison of two spans changes. The third refines some coordinates by rational lines and uses linear covers on the remaining large classical factors. The permutation source in all three cases comes from [moving](../10_abelian/1_projections.md#10_abelian/1_projections::lem::moving) for the simultaneous row corrections and from [paired_source](../11_bounds/3_small.md#11_bounds/3_small::lem::paired_source) for a chief factor. Both constructions use the original covers and accommodate arbitrary correlations in the retained pair.

<a id="12_graph/1_main::thm::first"></a>`thm::first` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Theorem (Fixed-parameter tractability by enumeration).**
One deterministic algorithm gives the full graph answer, including both automorphism groups by generators, with
$$
                  T(n,d)\le 2^{O(d\log(d+2))}(n+2)^{O(1)}
                         \qquad(n,d\ge0).
$$

**Proof.**
Use [elementary_span](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span) on the faithful group of a batch. This gives $L(t)=t\log(t+2)$ on $t$ letters. Apply [entries](../7_vectors/5_entries.md#7_vectors/5_entries::prop::entries) and [ordinary](../7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary). Take $\mathsf F(D)=D\log(D+2)$ and use [cubic_strings](../2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings) for $\nu=3$ in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Each successful branch of an ordered batch pair contributes one combined span coset regardless of how many permutations were tested. Thus the factorial cost enters local work alone.

By [transfer](#12_graph/1_main::thm::transfer) we pay $2^{O(r_D^2+D\log(D+2))}(n+2)^{O(1)}$. Since $D\le\max(5,d)$, [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb) bounds the exponent of two by $O(1+d\log(d+2))$. Absorb the constant into the polynomial factor. The exponent of $n+2$ is independent of $d$. $\blacksquare$

---

<a id="12_graph/1_main::thm::linear"></a>`thm::linear` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Theorem (Single-exponential degree dependence).**
One deterministic algorithm for the same problem, including the two generator lists, has
$$
                          T(n,d)\le 2^{O(d)}(n+2)^{O(1)}
                                  \qquad(n,d\ge0).
$$

**Proof.**
Use [span](../6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) to obtain $L(t)=t$. The input and output are exactly those needed in [entries](../7_vectors/5_entries.md#7_vectors/5_entries::prop::entries), even for a nonscalar correcting algebra. The proof there restores all cosets of the first restriction and accounts for $u>D$ by a polynomial in the leaf dimension. Apply [ordinary](../7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary) with $\mathsf F(D)=D$ and the choice $\nu=3$ from [cubic_strings](../2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings) in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Substitute in [transfer](#12_graph/1_main::thm::transfer). By [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb) we have $r_D^2=O(D)$, and $D\le\max(5,d)$. This proves the bound for all degrees. $\blacksquare$

---

<a id="12_graph/1_main::thm::main"></a>`thm::main` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](../1_model/1_target.md#1_model/1_target::def::uniform), [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Theorem (Graph isomorphism at bounded maximum degree).**
There is a single deterministic program with absolute integer constants $C>0$ and $a,b\ge0$ such that on every pair of finite simple undirected graphs of order $n$ and maximum degree at most $d$ the program decides isomorphism, gives an isomorphism when one exists and returns generators for both full automorphism groups on either outcome within
$$
                  T(n,d)\le C\,2^{a\lceil\log(d+2)\rceil^2}(n+2)^b
                      \qquad(n,d\ge0).
$$
Equivalently, there are absolute positive integers $a',b'$ such that for all $n\ge2$ and $d\ge1$ the same program satisfies
$$
                  T(n,d)\le d^{a'\lceil\log d\rceil}n^{b'}
                         =d^{O(\log d)}n^{O(1)} .
$$
The program reads no degree promise. The graphs may be disconnected and need not be regular.

**Proof.**
Use [mixed](../7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed) in [ordinary](../7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary) with $\mathsf F(D)=r_D^2$ and $\nu=2$ from [square_strings](../2_groups/1_presentations.md#2_groups/1_presentations::cor::square_strings). The [transfer](#12_graph/1_main::thm::transfer) theorem gives the full answer in $2^{O(r_D^2)}(n+2)^{O(1)}$ bit operations. The [padding](../1_model/1_target.md#1_model/1_target::lem::padding) estimate gives the stated bound for every $d\ge\delta$.

For $d\ge2$ use $\lceil\log(d+2)\rceil=O(\log d)$ and $2^{\log d}=d$. For $n\ge2$ absorb fixed factors and the shift in $n+2$ into the power of $n$, also when $d=1$ and the degree factor is one. The reduction in [flags](#12_graph/1_main::thm::flags) includes isolated vertices and the empty pair. $\blacksquare$

---

<a id="12_graph/1_main::cor::window"></a>`cor::window` << [2_groups/1_presentations::def::graph_time](../2_groups/1_presentations.md#2_groups/1_presentations::def::graph_time)

**Corollary (Polynomial range).**
For every fixed $c>0$ the algorithm runs in polynomial time on the class
$$
                       \log(d+2)\le c(\log(n+2))^{1/2}.
$$
At $d=n-1$ with $n\ge2$ the bound is $2^{O(\log^2(n+2))}$.

**Proof.**
In the stated range $\lceil\log(d+2)\rceil^2\le(c+1)^2\log(n+2)$. Insert this in [main](#12_graph/1_main::thm::main). For the unrestricted degree bound $\log(d+2)=\log(n+1)$, giving the second estimate. The latter substitution alone does not yield a polynomial bound for general graphs.

For comparison write $x=\log(n+2)$. The bounds of [first](#12_graph/1_main::thm::first) and [linear](#12_graph/1_main::thm::linear) already give polynomial time for $d=O(x/\log(x+2))$ and $d=O(x)$, respectively. In the new range $d+2$ can be as large as $2^{c x^{1/2}}$ for any fixed $c>0$. The program is independent of the choice of $c$.

For comparison with [HJ](../references.md#references::ref::HJ) write $L=\log(\delta+2)$ for the measured degree. Then $1\le L\le x$, so $L^2+x\le2Lx$. The ratio $(L^2+x)/(Lx)=L/x+1/L$ tends to zero when $L$ tends to infinity and $L=o(x)$. This compares upper bounds on logarithmic time. $\blacksquare$

---

## From decisions to all maps

<a id="12_graph/1_main::lem::recovery"></a>`lem::recovery` << [1_model/1_target::def::instance](../1_model/1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](../1_model/1_target.md#1_model/1_target::def::words)

**Lemma (Recovering all maps from uncolored decisions).**
For graphs of order $n$ and maximum degree at most $d$, the full answer requires only polynomial work and $O((n+2)^4)$ uncolored isomorphism decisions on graphs of order $O((n+2)^2)$ and maximum degree at most $d+3$.

**Proof.**

1. **Prescribing images.** A partial bijection prescribes distinct targets for distinct source vertices. Give each prescribed pair its own color, shared by the two copies, and give the remaining vertices one common color. Number the colors from zero. At every vertex of color $i$ attach two new leaves and a path of $i+2$ edges starting at that vertex. All new vertices are private. The old vertices now have degree at least three and at most $d+3$. All new vertices have degree at most two.

   The subgraph on the old vertices is the input graph. Removing these vertices leaves at each attachment two singletons and a path on $i+2$ vertices, so its color can be read back. Each color-preserving isomorphism extends by matching the paths and the leaves. Hence an uncolored decision tests exactly whether the partial bijection extends. Both graphs have the same number of vertices in each color and at most $n+1$ colors. Their new orders agree and are $O((n+2)^2)$.

2. **Completing a map.** Test the original graphs. After any positive test, choose an unpaired source vertex and try the unused targets successively, retaining the first pair for which the enlarged partial bijection still extends. There is at least one such target. At most $n^2$ further tests complete a feasible partial map.

3. **Both groups.** On two copies of one input, fix the first $i-1$ vertices pointwise and test every unused image of vertex $i$. Complete one automorphism $g_y$ for each successful image $y$. If $g$ is another such automorphism, then $gg_y^{-1}$ fixes the first $i$ vertices. Thus the chosen maps represent all right cosets of the next stabilizer in the preceding one. The last stabilizer is trivial. Induction back up the chain gives generators of the whole group.

   For each graph there are at most $n^2$ trials, each using at most $1+n^2$ decisions. The list has at most $n^2$ elements. Run both self comparisons even after a negative cross comparison. For $n=0$ return the empty bijection and empty lists directly. All graph words and the output have polynomial length by [padding](../1_model/1_target.md#1_model/1_target::lem::padding). $\blacksquare$
