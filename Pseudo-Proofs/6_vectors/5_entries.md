---
namespace: 6_vectors/5_entries
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../1_groups/3_services.md
  - ../2_algebra/2_solvable.md
  - ../3_tables/1_labels.md
  - ../4_positions/2_lifts.md
  - ../4_positions/3_batches.md
  - ../4_positions/4_ordinary.md
  - ../5_auxiliary/18_algorithm.md
  - 1_slots.md
  - 3_coordinates.md
  - 4_sources.md
---

# Computing a coordinate entry without a factorial enumeration

Use two tables. The outer table matches batches. The inner one tests small supports inside a batch, after a single span alignment using auxiliary subspace transport. The number of ways to align that span will enter only the work at one node.

## Selecting a batch

<a id="6_vectors/5_entries::lem::choose"></a>`lem::choose` << [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes), [1_groups/1_presentations::def::composition](../1_groups/1_presentations.md#1_groups/1_presentations::def::composition)

**Lemma (Amortized orbit bound).**

Let $R\in\Gamma_d$ act on $D_0\ge1$ points, with $d\ge5$. From generators build a single hierarchy and assign to each $K\le R$ an integer $\Phi(K)$ that is monotone under inclusion and lies between $1$ and $2^{291D_0}$. If $E$ is $K$-invariant and $1\le b\le\min(d,|E|)$, one can select $F\subseteq E$ with $b\le |F|\le2b$ so that
$$
    |F^K|\Phi(J)\le D_0\,Q(d,b)\,2^{|B|}\Phi(K),
    \qquad Q(d,b)=\sum_{i=0}^b\binom di,
$$
whenever $B$ contains a $K$-translate of $F$ and $J\le K$ preserves $B$. Building the hierarchy and selecting $F$ take polynomial time. The algorithm need not evaluate $\Phi$.

**Proof.**

1. **Fixed hierarchy.** On the initial orbits use [blocks](../1_groups/1_presentations.md#1_groups/1_presentations::lem::blocks) repeatedly. At each level transport one primitive partition to all translates. Add a root with the orbits as children, even if there is a single orbit. All leaves are points. Apart from the added root each internal node has at least two children. Counting edges gives a sum of arities at most $3D_0$.

   At a node $v$ of arity $m_v$ let $K[v]$ be the image of its setwise stabilizer in $K$ on the children. Put

   $$
                            \Phi(K)=\prod_{v:\,m_v>d}|K[v]|.
   $$

   The root image is trivial. At any other node with $m_v>d$, the primitive image $R[v]$ cannot contain $A_{m_v}$. This would give a nonabelian simple section of order at least $(d+1)!/2>d!$, contradicting [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section). The primitive order estimate used in the proof of [primitive](../1_groups/2_sections.md#1_groups/2_sections::lem::primitive) gives $|R[v]|\le4^{m_v}\le 2^{97m_v}$. Also $K[v]\le R[v]$, and inclusion of groups gives inclusion at each node. The total arity bound now gives $\log\Phi(K)\le97\cdot3D_0$ and proves monotonicity.

2. **Selection.** Descend while one child contains more than $b$ points of $E$. At the stopping node take children with nonempty intersection with $E$ in a fixed order, stopping once at least $b$ points are covered. Take for $F$ their union intersected with $E$. Each child contributes at most $b$ points, and at most $b$ children are selected.

   More explicitly, the current node always contains at least $b$ points of $E$. We only move to a child containing **more** than $b$, so such a child cannot be a leaf. At the end the number covered before the last selected child is at most $b-1$. Including that child gives $b\le|F|\le2b-1$. The extra root handles the one-point domain as well.

3. **Charging a child.** Work at the translated node $v$ realizing a translate $F'\subseteq B$. The orbit of $v$ has size at most $D_0$, since nodes at its level are disjoint. Its stabilizer acts on the possible sets $F'$ through $K[v]$, by invariance of $E$. If $m_v\le d$ there are at most $Q(d,b)$ possibilities there.

   Otherwise let $K_v$ and $J_v$ be the stabilizers of the node. An element of $K_v$ fixing all children setwise fixes $F'$ because it preserves $E$. Hence we can count its images via $K[v]$. Split that local group into cosets of $J[v]$. With a right action use the cosets $J[v]t$, so that the images in a coset form a translate of the $J[v]$-orbit. This latter orbit has size at most $2^{|B|}$, since $J_v$ preserves $B$ and $F'\subseteq B$.

   The local index is at most $\Phi(K)/\Phi(J)$ because all other factors are monotone. Multiplying by the at most $D_0$ node images proves the inequality, also in the small-arity case where the ratio of potentials is at least one. $\blacksquare$

---

## The table inside a batch

<a id="6_vectors/5_entries::def::oracle"></a>`def::oracle` << [4_positions/3_batches::def::mixed](../4_positions/3_batches.md#4_positions/3_batches::def::mixed), [4_positions/4_ordinary::def::tasks](../4_positions/4_ordinary.md#4_positions/4_ordinary::def::tasks), [6_vectors/4_sources::def::weight](4_sources.md#6_vectors/4_sources::def::weight)

**Definition (Mixed inputs with small local groups).**
Assume $d\ge5$, $D\le d^{10}$, $\ell_v\le10^5 r^2$ at every position and position image in $\Gamma_d$. The symbol $N$ measures the explicit input including the listed local groups and the characteristic by value. Keep
$$
    t=\max\left(1,\lceil\log(D+1)\rceil,\max_v\lceil\ell_v\rceil\right)
$$
fixed throughout, omitting the last term on an empty domain. The auxiliary test uses one subspace on each side, a commuting algebra and a faithful permutation group on the batch letters. The bound on its degree will be $O(d)$, so [auxiliary](../5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::thm::auxiliary) applies.

---

<a id="6_vectors/5_entries::lem::supports"></a>`lem::supports` << [4_positions/3_batches::def::batch](../4_positions/3_batches.md#4_positions/3_batches::def::batch), [4_positions/3_batches::def::entry](../4_positions/3_batches.md#4_positions/3_batches::def::entry), [def::oracle](#6_vectors/5_entries::def::oracle)

**Lemma (Table of tests at a fixed batch).**
Use [oracle](#6_vectors/5_entries::def::oracle). In one aligned branch suppose we have the entire coset for the span condition on $M_B$. Then we can compute the relaxed entry in that branch with
$$
 \begin{aligned}
  &2^{O(r^4)} &&\text{recursive vector calls},\\
  &2^{O(D+d)}N^{O(1)} &&\text{additional bit operations}.
 \end{aligned}
$$
No external intersections are needed. The vector space dimension never increases in the recursive calls.

**Proof.**

1. **Alignment.** Use the branch $H_B^\circ h_0$ as in [entry_coset](../4_positions/3_batches.md#4_positions/3_batches::lem::entry_coset). Move the target back by $h_0$. Take a batch representative $g_0$ of the span coset, rejecting if empty. Find its correcting unit $c_0$ by [unit_test](../4_positions/2_lifts.md#4_positions/2_lifts::lem::unit_test). Set $z=y\rho(h_0)^{-1}(\rho(g_0)c_0)^{-1}$ in $U=U_B$.

   Temporarily use $P_B\times Y_B$ independently, retaining the source algebra $A_B$ and the maps $s(g)$ of [entry](../4_positions/3_batches.md#4_positions/3_batches::def::entry). By [compatible](../4_positions/3_batches.md#4_positions/3_batches::lem::compatible), the independent test asks for all pairs $(g,v)$ with

   $$
                   x s(g)\rho(v) f=z,\qquad f\in D_{*,B}^\times .
   $$

   Here $P_B$ is the subgroup part of the span answer before translation by $g_0$. Obtain the algebra $A_B$ by imposing $Uc\subseteq U$ on the coefficients of $c\in C$ and restricting a basis of the solution space to $U$. For $g\in P_B$ the required $c_g$ in the definition of $s(g)$ is obtained by a single unit test. We need these lifts only for specified elements.

2. **Rows.** Use a triple $(I,U_0,J)$ from [tests](../4_positions/2_lifts.md#4_positions/2_lifts::def::tests) with $\varnothing\ne I\subseteq B$ and $|I|\le t$. Write $L=L(I,U_0,J)$ inside $P_B$. Keep different rows even when they have equal kernels. Relabeling all three subsets by $g$ carries $L$ to $L'=g^{-1}Lg$. Require the prescribed row image and

   $$
                            (xD_L)s(g)\rho(v)=zD_{L'} .
   $$

   Indeed $s(g)^{-1}D_Ls(g)=D_{L'}$ by the lift rules, and $\rho(v)$ commutes with all these maps. A different lift contributes a unit in the preserving algebra, hence in every test algebra. Thus the action on a row and a cyclic subspace respects products and inverses. The entries obey [table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table).

3. **One job per target row and coset.** For each target row enumerate all left cosets $g_1L'$ in $P_B$ by a coset search using membership in $L'$. Invert representatives if enumerating right cosets. A coset determines its source row, because $L'$ stabilizes the target row. There is no need to know an isomorphism between any two rows in advance.

   Indeed if the target row is $q$ and $g=g_1 l$ with $l\in L'$, its source row is $q^{g^{-1}}=q^{l^{-1}g_1^{-1}}=q^{g_1^{-1}}$. This is the reason for using $g_1 L'$ here. In general $L'g_1$ does not have this property.

   The number of marked regular identity points is at most $t+1=O(r^2)$, with at most $D2^t$ images apiece. There are also at most $p(|B|)=O(r^3)$ watched positions with at most $D$ images apiece. Thus the logarithm of the number of jobs, including the enumeration of the triples, is

   $$
           O\bigl((t+1)(t+\log(D+1))+p(|B|)\log(D+1)\bigr)=O(r^4).
   $$

   By [units](../4_positions/2_lifts.md#4_positions/2_lifts::lem::units), the cyclic subspace test asks for $xs(g)\rho(v)f_{L'}=z$ for a unit of $D_{L'}$. Throughout $g_1L'$ the coset $s(g)D_{L'}^\times$ is constant. Make one recursive vector call in $Y_B$ with coefficient algebra $D_{L'}$, source $xs(g_1)$ and target $z$. It uses the space $U$ and the restricted action of the full complementary ambient group. Pair its answer with $g_1L'$ and merge the pieces of the same entry by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets).

   Obtain generators of $L'$ by Schreier's method during the coset search. Start with the induced rows for $A_B$ and lifts of those generators and their inverses. These belong to $D_{L'}$, and their algebra contains every lift by the product rule, since every defect and its inverse belong to $A_B$. Reduce to a basis, append every pairwise product and reduce again. At a stationary span multiplication is closed. Each strict increase raises dimension, so at most $1+(\dim U)^2$ rounds suffice. Canonical row reduction in the ambient matrix coordinates gives a basis independent of the chosen list.

   To check the reverse inclusion in this computation, express any $l\in L'$ as a word in the Schreier generators and their inverses. The product of their chosen lifts is $s(l)a$ for some $a\in A_B^\times$. Multiplication by $a^{-1}$ recovers $s(l)$ inside the computed algebra. It then contains $s(l)A_B$ for every $l$, hence contains the defining sum. The generators all lie in that sum, which is already an algebra.

4. **All rows.** Use [subsets](../3_tables/1_labels.md#3_tables/1_labels::lem::subsets) on the invariant family of triples. Intersections are computed by [equalizer](../4_positions/4_ordinary.md#4_positions/4_ordinary::lem::equalizer) on at most $D$ positions, first in $P_B\times Y_B$ for the row tests and later in $M_B\times Y_B$ to restore the original constraint. The regular domains have size at most $D2^t$. The entire additional cost is $2^{O(D+d)}N^{O(1)}$, using $r^4=O(d)$.

   For a fixed surviving pair put $w=xs(g)\rho(v)$. Both $s(g)$ and $\rho(v)$ are invertible on $U$, and $s(g)$ commutes with all complementary ambient matrices. Since multiplication by $v$ permutes the ambient labels, up to scalar on their lifts, the vectors $w\rho(a)$ for $a\in\widehat Y_B$ span $U$. If $f_1,f_2$ are the correcting units for two rows, then

   $$
           w\rho(a) f_1=z\rho(a)=w\rho(a) f_2
                  \quad(a\in\widehat Y_B).
   $$

   Thus $f_1=f_2$ on $U$. As the row permutation is bijective, every target row occurs. The common map and its inverse lie in all $D_{L'}$ and hence give an element of $D_{*,B}^\times$. Conversely one such unit passes every row.

   Denote the independent answer by $Q\subseteq P_B\times Y_B$, identifying pairs with their products on disjoint domains. Because $g_0$ commutes with $Y_B$, the candidates before the final branch condition are $Q g_0 h_0$. The relaxed answer in this branch is

   $$
                     \bigl((Q g_0)\cap H_B^\circ\bigr)h_0 .
   $$

   This removes the common right factor $h_0$ before taking the intersection. Both sets in the parentheses are inside $M_B\times Y_B$. The intersection enforces exactly the original relation between the two coordinates by [entry_coset](../4_positions/3_batches.md#4_positions/3_batches::lem::entry_coset). $\blacksquare$

---

<a id="6_vectors/5_entries::prop::mixed"></a>`prop::mixed` << [def::oracle](#6_vectors/5_entries::def::oracle), [4_positions/3_batches::def::mixed](../4_positions/3_batches.md#4_positions/3_batches::def::mixed), [6_vectors/4_sources::def::weight](4_sources.md#6_vectors/4_sources::def::weight)

**Proposition (Time for mixed transport).**
For inputs of [oracle](#6_vectors/5_entries::def::oracle) the entire exact mixed transporter is computable without external requests in
$$
                   2^{O(\omega+d)}N^{O(1)}
$$
bit operations.

**Proof.**

1. **The original positions.** Write $D_0$ for the initial degree. For $D_0=0$ compare cyclic subspaces. Otherwise build the hierarchy in [choose](#6_vectors/5_entries::lem::choose) once on the initial position image $R$. Keep the original names of all remaining positions. For the analysis each node carries a subgroup $K\le R$ preserving the retained set and inducing exactly the current position image on that set. Start with $K=R$.

   Select any nonempty class $E$ of width $a$ in the current domain and let $b=\max(1,\lfloor d/a\rfloor)$. Take $F=E$ if $|E|<b$. Otherwise use [choose](#6_vectors/5_entries::lem::choose). Use as batches the unions of a translate of $F$ with a nonempty subset of at most $t$ positions of the current domain. This invariant family covers every required subset. Each batch $B$ satisfies

   $$
                |B|\le 2b+t=O(d),\qquad
                \sum_{v\in B}\ell_v\le 2ba+t^2=O(d+r^4).
   $$

   For any child at $B$, restrict $K$ to the inverse image of the position image of $H_B^\circ$ in the current domain. Call this subgroup $J$. It preserves $B$ and the retained complement, and induces the child's exact position image there by [products](../4_positions/3_batches.md#4_positions/3_batches::lem::products). This tracks the subgroup even if some discarded positions still move. Selection uses only the current class and the original hierarchy.

   The extra information can be kept explicitly. Store the fixed hierarchy on all $D_0$ points once, together with compressed generators of $K$ at the current node. The restriction $K\to R_{\rm cur}$ to the current positions is onto by induction.

   The position image of $H_B^\circ$ is given inside $R_{\rm cur}$. Compute its inverse image by taking the restriction kernel and lifts of those generators. This is $J$. Its action on the next retained set is onto the next position image. Use $J$ as the next $K$ even if some part now acts only on discarded positions. The selection rule can be run on the original hierarchy with $E$ a subset of the original points.

2. **Span alignment.** In $M_B$ take the subgroup of elements with identity local maps at all positions. This subgroup acts faithfully on the positions in $B$. Its index is at most the product of the orders of the local groups in $B$. Indeed two elements with the same array of local maps have quotient in that subgroup, with the order of the quotient chosen to cancel the arrays. A transversal and generators follow by coset search and Schreier's method.

   For the array argument, write $g$ as a permutation of positions with a local map at each source position. If $g,g'$ have the same array, a point above $i^g$ is moved back to $i$ by $g^{-1}$ and then forward by $g'$. The two local maps cancel. Thus $g^{-1}g'$ lies in the subgroup with identity local maps. This bounds its index by the number of arrays, regardless of which position permutations occur in $M_B$.

   For each right coset move the target back by the representative. One call of [auxiliary](../5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::thm::auxiliary) on the faithful subgroup gives its entire contribution to the span transporter. Use the original coefficient algebra. Combine the answers by ternary closure of the span condition. There are at most $2^{O(d+r^4)}$ cosets. Since $|B|=O(d)$ and $r^4=O(d)$, the total cost of all these tests for this batch pair is

   $$
                 2^{O(d+r^4)}\,2^{O(|B|)}N^{O(1)}
                     = 2^{O(d)}N^{O(1)}.
   $$

   The full span answer enters [supports](#6_vectors/5_entries::lem::supports) once regardless of how many cosets succeeded. In particular, the transversal is internal to this node. Its size does not multiply the number of children.

3. **Branching.** The number of batches is at most $|F^K|(D_0+1)^t$. For the number $m$ of recursive calls at the current node, charge pairs of batches, the at most $48^{|B|}$ branches per pair from [products](../4_positions/3_batches.md#4_positions/3_batches::lem::products), and the jobs in [supports](#6_vectors/5_entries::lem::supports). Since $|B|\le |F|+t$, for every child $J$ we obtain

   $$
        m\,\Phi(J)^2\le 2^{O(|F|h(a)+r^4)}\,\Phi(K)^2 .
   $$

   Indeed if $F=E$ its orbit is trivial. Otherwise apply [choose](#6_vectors/5_entries::lem::choose) and $Q(d,b)\le\binom{d+b}{b}\le(e(1+2a))^b$, since $d\le 2ab$. The square pays for both batch indices, and no orbit bound in isolation is required.

   To see the bound on $Q$, pad a subset of size $i\le b$ with $b-i$ copies of one extra symbol. This embeds the family in the size-$b$ multisets over $d+1$ symbols, counted by $\binom{d+b}{b}$. Since $d/b\le2a$, the elementary binomial bound gives $\log Q(d,b)=O(b h(a))$. For a child of the selected batch, both hypotheses of the orbit estimate hold. Its subgroup preserves the batch, which contains a translate of $F$. The two factors of $D_0$, the ordered batch extensions and the support tests cost $2^{O(r^4)}$. Also $48^{|B|}\le 2^{O(|F|+t)}$. These are exactly the factors charged in the displayed inequality.

   At a full step $|F|\ge b\ge d/(2a)$ and $a\le 10^5 r^2$. Thus $r^4=O(|F|)$ using $r^6=O(d)$. A shorter step removes the entire class. With at most $10^5r^2$ distinct integer widths, these shorter steps contribute $O(r^6)=O(d)$ on a path. Every child discards a translate of $F$, so the sum of $|F|h(a)$ along the path is at most $\omega$.

   Divide mass one equally at each branching among the actual child occurrences. Multiplying the inequalities down a path cancels the intermediate potentials, and $\Phi(R)^2\le2^{582D_0}$ with $D_0\le\omega$. Thus every leaf receives at least $2^{-O(\omega+d)}$. Depth is at most $D_0$, so even counting repeated calls there are at most $2^{O(\omega+d)}$ nodes.

   In detail, for a path with successive groups $K_i$ and actual positive branching numbers $m_i$, multiply the inequalities for the chosen child at each step to obtain

   $$
       \prod_i m_i
       \le \frac{\Phi(R)^2}{\Phi(K_{\rm last})^2}
            2^{O(\sum_i |F_i|h(a_i)+\sum_i r^4)}
       \le 2^{O(\omega+d)}.
   $$

   Its final share is $1/\prod_i m_i$. This calculation uses the potential of the subgroup on the original points at every step. Restarting the hierarchy on each smaller position set would lose the cancellation.

4. **Restoration and size.** Generate the translates and their transporters by orbit search. There are at most $2^{D_0}$ distinct batches. Assemble the outer table and restore exactness by [exact](../4_positions/3_batches.md#4_positions/3_batches::prop::exact). The intersection algorithm of [equalizer](../4_positions/4_ordinary.md#4_positions/4_ordinary::lem::equalizer) applies also to these outer requests. This gives at most $2^{O(\omega+d)}$ requests in total, including auxiliary calls and restoration.

   Each node handles at most $2^{2D_0}$ ordered pairs of batches. By [supports](#6_vectors/5_entries::lem::supports) and [equalizer](../4_positions/4_ordinary.md#4_positions/4_ordinary::lem::equalizer), the support tables and position intersections, including generation of all lists, cost $2^{O(D_0+d)}N^{O(1)}$ there. Since $D_0\le\omega$, multiplying this bound by the number of nodes gives $2^{O(\omega+d)}N^{O(1)}$.

   For a recursive call pass the original hierarchy and the compressed subgroup on the original points described in step 1, along with the actual subgroup on the retained positions, the ambient generator matrices, the new coefficient basis and two vectors. All matrices act on subspaces of the original vector space over the original field. The record size stays polynomial in the original input and explicit regular domains, independently of depth. Induction on the remaining positions gives correctness, using [exact](../4_positions/3_batches.md#4_positions/3_batches::prop::exact) after the child calls at each node. Summing the local costs gives the claimed estimate. $\blacksquare$

---

## The fourth-power table

<a id="6_vectors/5_entries::prop::leaf"></a>`prop::leaf` << [6_vectors/3_coordinates::def::leaf](3_coordinates.md#6_vectors/3_coordinates::def::leaf), [6_vectors/4_sources::def::weight](4_sources.md#6_vectors/4_sources::def::weight), [1_groups/1_presentations::def::table](../1_groups/1_presentations.md#1_groups/1_presentations::def::table)

**Proposition (Cost of a homogeneous leaf).**
Let $\Omega$ bound $\omega$ in every mixed call from this leaf with $\log m\le d^5$, taking $\Omega=0$ if there are none. The ordinary vector transporter uses one table on the actual group, with size polynomial in $N$. Outside the table solver it costs at most
$$
                       2^{O(\Omega)} F_d^{O(1)}N^{O(1)}
$$
bit operations and makes no external requests.

**Proof.**

1. **Entries.** Apply [coordinate](3_coordinates.md#6_vectors/3_coordinates::lem::coordinate). If $\log m\le d^5$, [reduce](3_coordinates.md#6_vectors/3_coordinates::prop::reduce) gives all hypotheses for [mixed](#6_vectors/5_entries::prop::mixed). Its input has size $P^{O(1)}N^{O(1)}$. If $\log m>d^5$, all positions are local and their number is at most $\log m$. Their log orders are at most $2\eta$ and the position image is a section of the acting group by [formal](3_coordinates.md#6_vectors/3_coordinates::lem::formal). Apply [local](../4_positions/4_ordinary.md#4_positions/4_ordinary::thm::local) with $\ell=2\eta$. Now $\eta^3=O(d^5)=O(\log m)$, so these calls take polynomial time in $N$. The fields have polynomial degree by [common_field](1_slots.md#6_vectors/1_slots::lem::common_field). Each entry on the original cover keeps only a compressed coset.

2. **Table.** Take $x^{\otimes4}$ and $y^{\otimes4}$ for the two vectors. The genuine coordinate maps compose and invert by [labels](3_coordinates.md#6_vectors/3_coordinates::lem::labels), so the computed entries have ternary closure. Matching them all is equivalent to carrying the full fourth powers to one another by injectivity. There are at most $m^{264}$ entries. The action on their labels and the entry records are explicit.

3. **Final scalar.** Treat zero directly. If $v^{\otimes4}=y^{\otimes4}$ for nonzero vectors, choose a linear functional $\lambda$ with $\lambda(v)\ne0$ and contract the last three tensor factors. This gives $\lambda(v)^3v=\lambda(y)^3y$. Thus $\lambda(y)\ne0$ and $v,y$ span the same line. The argument works also in characteristic two.

   In particular the subgroup part of the fourth-power answer preserves the source line. Move the target back by its representative in the original action. Impose the required multiplier by [scalar_preimage](../2_algebra/2_solvable.md#2_algebra/2_solvable::lem::scalar_preimage) on that subgroup and restore the representative. The fourth power alone could identify two different vectors differing by a fourth root of unity. This final test restores exact vector equality. Field extension preserves and reflects the original equality. $\blacksquare$
