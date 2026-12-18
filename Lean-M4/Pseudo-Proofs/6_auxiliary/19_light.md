---
namespace: 6_auxiliary/19_light
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../4_tables/1_labels.md
  - ../5_positions/1_support.md
  - ../5_positions/2_lifts.md
  - ../5_positions/3_batches.md
  - ../5_positions/4_ordinary.md
  - 18_algorithm.md
---

# Mixed transport on positions of small log order

A large batch can have a large permutation group. We first separate two costs. One is finding a coset for the spans on the batch. The other is using this one answer to build all the tests on the complement. Only the second calculation creates descendants.

<a id="6_auxiliary/19_light::def::row_cost"></a>`def::row_cost` << [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [5_positions/3_batches::def::batch](../5_positions/3_batches.md#5_positions/3_batches::def::batch), [5_positions/3_batches::def::entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry), [5_positions/2_lifts::def::tests](../5_positions/2_lifts.md#5_positions/2_lifts::def::tests)

**Definition (Row count for a supplied span coset).**
For a mixed problem on $D\ge0$ positions, write
$$
  \lambda_D=\lceil\log(D+2)\rceil,\qquad
  \ell_{\max}=\max_i\lceil\ell_i\rceil,\qquad
  \mathsf J(D,t,\ell_{\max})=(t+1)(\lambda_D+\ell_{\max})+\lambda_D^4 .
$$
For an empty set of positions take $\ell_{\max}=0$ and note that $\lambda_0=1$. Here $t$ is the integer support threshold, $\ell_i$ the local log order and $\ell_i=0$ at a letter. Use $N\ge16$ for the size of the explicit data, including all regular domains and the characteristic by value. In a branch $H_B^\circ h_0$, pull the target back by $h_0$. The required span coset is the full set of $g\in M_B$ taking $U_B$ to the pulled-back target span up to a correcting unit of $C$.

---

<a id="6_auxiliary/19_light::lem::supports"></a>`lem::supports` << [def::row_cost](#6_auxiliary/19_light::def::row_cost), [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [5_positions/3_batches::def::entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry), [5_positions/2_lifts::def::tests](../5_positions/2_lifts.md#5_positions/2_lifts::def::tests), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Rows after a span comparison).**
Given this span coset in one branch, the relaxed entry in that branch takes at most $2^{O(\mathsf J)}$ mixed transport calls on the complementary positions and $2^{O(D+\mathsf J)}N^{O(1)}$ further bit operations. Here $\mathsf J=\mathsf J(D,t,\ell_{\max})$. The dimension does not increase on any complementary call. The coefficient algebra may be nonscalar.

**Proof.**

1. **Alignment.** Use the branch $H_B^\circ h_0$ as in [entry_coset](../5_positions/3_batches.md#5_positions/3_batches::lem::entry_coset). Move the target back by $h_0$. Take a batch representative $g_0$ of the span coset, rejecting if empty. Find its correcting unit $c_0$ by [unit_test](../5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test). Set $z=y\rho(h_0)^{-1}(\rho(g_0)c_0)^{-1}$ in $U=U_B$.

   Temporarily use $P_B\times Y_B$ independently, retaining the source algebra $A_B$ and the maps $s(g)$ of [entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry). By [compatible](../5_positions/3_batches.md#5_positions/3_batches::lem::compatible), the independent test asks for all pairs $(g,v)$ with

   $$
                   x s(g)\rho(v) f=z,\qquad f\in D_{*,B}^\times .
   $$

   Here $P_B$ is the subgroup part of the span answer before translation by $g_0$. Obtain the algebra $A_B$ by imposing $Uc\subseteq U$ on the coefficients of $c\in C$ and restricting a basis of the solution space to $U$. For $g\in P_B$ the required $c_g$ in the definition of $s(g)$ is obtained by a single unit test. We need these lifts only for specified elements.

2. **Rows.** Use a triple $(I,U_0,J)$ from [tests](../5_positions/2_lifts.md#5_positions/2_lifts::def::tests) with $\varnothing\ne I\subseteq B$ and $|I|\le t$. Write $L=L(I,U_0,J)$ inside $P_B$. Keep different rows even when they have equal kernels. Relabeling all three subsets by $g$ carries $L$ to $L'=g^{-1}Lg$. Require the prescribed row image and

   $$
                            (xD_L)s(g)\rho(v)=zD_{L'} .
   $$

   Indeed $s(g)^{-1}D_Ls(g)=D_{L'}$ by the lift rules, and $\rho(v)$ commutes with all these maps. A different lift contributes a unit in the preserving algebra, hence in every test algebra. Thus the action on a row and a cyclic subspace respects products and inverses. The entries obey [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table).

3. **One job per target row and coset.** For each target row enumerate all left cosets $g_1L'$ in $P_B$ by a coset search using membership in $L'$. Invert representatives if enumerating right cosets. A coset determines its source row, because $L'$ stabilizes the target row. There is no need to know an isomorphism between any two rows in advance.

   Indeed if the target row is $q$ and $g=g_1 l$ with $l\in L'$, its source row is $q^{g^{-1}}=q^{l^{-1}g_1^{-1}}=q^{g_1^{-1}}$. This is the reason for using $g_1 L'$ here. In general $L'g_1$ does not have this property.

   At most $t+1$ regular identity points are marked. Each has at most $D\,2^{\ell_{\max}}$ images. Watched positions add at most $p(|B|)=O(\lambda_D^3)$ points with at most $D$ images by [cubic](../2_groups/2_sections.md#2_groups/2_sections::thm::cubic). Recording the three subsets in increasing order costs at most $O((t+1+p(|B|))\lambda_D)$ bits, including lengths by padding. The log number of target rows with their cosets is therefore at most
   $$
                O\bigl((t+1)(\lambda_D+\ell_{\max})+\lambda_D^4\bigr).
   $$

   By [units](../5_positions/2_lifts.md#5_positions/2_lifts::lem::units), the cyclic subspace test asks for $xs(g)\rho(v)f_{L'}=z$ for a unit of $D_{L'}$. Throughout $g_1L'$ the coset $s(g)D_{L'}^\times$ is constant. Make one mixed transport call in $Y_B$ with coefficient algebra $D_{L'}$, source $xs(g_1)$ and target $z$. It uses the space $U$ and the restricted action of the full complementary ambient group.

   For the source row determined by $g_1$ one has $L=g_1L'g_1^{-1}$. If the answer on the complement is $A v_0$, the corresponding piece is a right coset,
   $$
                    (g_1L')\times (A v_0)=(L\times A)(g_1,v_0).
   $$
   Skip empty answers and merge the pieces of the same entry by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets).

   Obtain generators of $L'$ by Schreier's method during the coset search. Start with the induced rows for $A_B$ and lifts of those generators and their inverses. These belong to $D_{L'}$, and their algebra contains every lift by the product rule, since every defect and its inverse belong to $A_B$. Reduce to a basis, append every pairwise product and reduce again. At a stationary span multiplication is closed. Each strict increase raises dimension, so at most $1+(\dim U)^2$ rounds suffice. Canonical row reduction in the ambient matrix coordinates gives a basis independent of the chosen list.

   To check the reverse inclusion in this computation, express any $l\in L'$ as a word in the Schreier generators and their inverses. The product of their chosen lifts is $s(l)a$ for some $a\in A_B^\times$. Multiplication by $a^{-1}$ recovers $s(l)$ inside the computed algebra. It then contains $s(l)A_B$ for every $l$, hence contains the defining sum. The generators all lie in that sum, which is already an algebra.

4. **All rows.** Use [subsets](../4_tables/1_labels.md#4_tables/1_labels::lem::subsets) on the invariant family of triples. Intersections are computed by [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer) on at most $D$ positions, first in $P_B\times Y_B$ for the row tests and later in $M_B\times Y_B$ to restore the original constraint. The regular domains are explicit in the input. The number of row operations and intersections is at most $2^{O(D+\mathsf J)}$, including the construction of the coset lists. These operations produce no additional complementary calls.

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

   This removes the common right factor $h_0$ before taking the intersection. Both sets in the parentheses are inside $M_B\times Y_B$. The intersection enforces exactly the original relation between the two coordinates by [entry_coset](../5_positions/3_batches.md#5_positions/3_batches::lem::entry_coset). $\blacksquare$

---

## One hierarchy for all the calls

<a id="6_auxiliary/19_light::def::widths"></a>`def::widths` << [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [5_positions/4_ordinary::def::tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [def::row_cost](#6_auxiliary/19_light::def::row_cost)

**Definition (Widths and the subspace algorithm).**
Fix $d\ge5$. Assume the initial position image $R$ lies in $\Gamma_d$, the initial number of positions is $D_0\le d^{10}$ and every local log order is at most $10^5r_d^2$. Use the mixed problem of [mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), including its possibly nonscalar coefficient algebra. For every position put
$$
      a_v=\max(1,\lceil\ell_v\rceil),\qquad
      h(a)=1+\lfloor\log a\rfloor,\qquad
      \omega(I)=\sum_{v\in I}h(a_v).
$$
Let $\omega$ be the sum on the initial set. Fix the integer
$$
 t=\max\bigl(\{1,\lceil\log(D_0+1)\rceil\}\cup\{a_v:v\text{ an initial position}\}\bigr)
$$
once at the root. Then $t=O(r_d^2)$ and $D_0\le\omega$.

For one subspace on each side in [tasks](../5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks) with a faithful group on $s$ letters, suppose a uniform deterministic algorithm returns the entire coset and a correcting unit for its representative when nonempty. It uses $2^{O(L(s))}N^{O(1)}$ bit operations without external requests. We consider $L(s)=s\log(s+2)$ and $L(s)=s$. In both cases the cost includes the characteristic by value. The subspace algorithm will be used only to obtain the span coset of [row_cost](#6_auxiliary/19_light::def::row_cost).


---

<a id="6_auxiliary/19_light::lem::choose"></a>`lem::choose` << [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Lemma (Amortized orbit bound).**

Let $R\in\Gamma_d$ act on $D_0\ge1$ points, with $d\ge5$. From generators build a single hierarchy and assign to each $K\le R$ an integer $\Phi(K)$ that is monotone under inclusion and lies between $1$ and $2^{291D_0}$. If $E$ is $K$-invariant and $1\le b\le\min(d,|E|)$, one can select $F\subseteq E$ with $b\le |F|\le2b$ so that
$$
    |F^K|\Phi(J)\le D_0\,Q(d,b)\,2^{|B|}\Phi(K),
    \qquad Q(d,b)=\sum_{i=0}^b\binom di,
$$
whenever $B$ contains a $K$-translate of $F$ and $J\le K$ preserves $B$. Building the hierarchy and selecting $F$ take polynomial time. The algorithm need not evaluate $\Phi$.

**Proof.**

1. **Fixed hierarchy.** On the initial orbits use [blocks](../2_groups/1_presentations.md#2_groups/1_presentations::lem::blocks) repeatedly. At each level transport one primitive partition to all translates. Add a root with the orbits as children, even if there is a single orbit. All leaves are points. Apart from the added root each internal node has at least two children. Counting edges gives a sum of arities at most $3D_0$.

   At a node $v$ of arity $m_v$ let $K[v]$ be the image of its setwise stabilizer in $K$ on the children. Put

   $$
                            \Phi(K)=\prod_{v:\,m_v>d}|K[v]|.
   $$

   The root image is trivial. At any other node with $m_v>d$, the primitive image $R[v]$ cannot contain $A_{m_v}$. This would give a nonabelian simple section of order at least $(d+1)!/2>d!$, contradicting [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). The primitive order estimate in the proof of [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive) gives $|R[v]|\le4^{m_v}$. We retain only $|R[v]|\le2^{97m_v}$ so the same estimate suffices throughout the forest calculations. Also $K[v]\le R[v]$, and inclusion of groups gives inclusion at each node. The total arity bound now gives $\log\Phi(K)\le97\cdot3D_0$ and proves monotonicity.

2. **Selection.** Descend while one child contains more than $b$ points of $E$. At the stopping node take children with nonempty intersection with $E$ in a fixed order, stopping once at least $b$ points are covered. Take for $F$ their union intersected with $E$. Each child contributes at most $b$ points, and at most $b$ children are selected.

   More explicitly, the current node always contains at least $b$ points of $E$. We only move to a child containing **more** than $b$, so such a child cannot be a leaf. At the end the number covered before the last selected child is at most $b-1$. Including that child gives $b\le|F|\le2b-1$. The extra root handles the one-point domain as well.

3. **Charging a child.** Work at the translated node $v$ realizing a translate $F'\subseteq B$. The orbit of $v$ has size at most $D_0$, since nodes at its level are disjoint. Its stabilizer acts on the possible sets $F'$ through $K[v]$, by invariance of $E$. If $m_v\le d$ there are at most $Q(d,b)$ possibilities there.

   Otherwise let $K_v$ and $J_v$ be the stabilizers of the node. An element of $K_v$ fixing all children setwise fixes $F'$ because it preserves $E$. Hence we can count its images via $K[v]$. Split that local group into cosets of $J[v]$. With a right action use the cosets $J[v]t$, so that the images in a coset form a translate of the $J[v]$-orbit. This latter orbit has size at most $2^{|B|}$, since $J_v$ preserves $B$ and $F'\subseteq B$.

   The local index is at most $\Phi(K)/\Phi(J)$ because all other factors are monotone. Multiplying by the at most $D_0$ node images proves the inequality, also in the small-arity case where the ratio of potentials is at least one. $\blacksquare$

---

<a id="6_auxiliary/19_light::prop::mixed"></a>`prop::mixed` << [def::widths](#6_auxiliary/19_light::def::widths), [def::row_cost](#6_auxiliary/19_light::def::row_cost), [5_positions/3_batches::def::batch](../5_positions/3_batches.md#5_positions/3_batches::def::batch), [5_positions/3_batches::def::entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry), [5_positions/1_support::def::width_cost](../5_positions/1_support.md#5_positions/1_support::def::width_cost)

**Proposition (Mixed transport with a choice of subspace algorithm).**
Under [widths](#6_auxiliary/19_light::def::widths) the exact transporter can be computed without external requests in
$$
                          2^{O(\omega+L(d))}N^{O(1)}
$$
bit operations. This includes all choices of local maps, not just the permutation of the positions.

**Proof.**

1. **Selecting an invariant family.** For $D_0=0$ compare the two cyclic spaces directly. Otherwise construct the hierarchy of [choose](#6_auxiliary/19_light::lem::choose) once, on the original position image $R$. Keep the names of the original positions. At each node let $I$ be the current set and retain a subgroup $K\le R$ preserving $I$ and inducing exactly the current position image on it. Initially $K=R$.

   If $I$ is nonempty, take the full nonempty class $E$ of positions of some width $a$. This class is $K$-invariant. Put $b=\max(1,\lfloor d/a\rfloor)$. If $|E|<b$ take $F=E$. Otherwise choose $F$ by [choose](#6_auxiliary/19_light::lem::choose). Take all distinct batches
   $$
            B=F^k\cup J',\qquad k\in K,\quad
                         J'\subseteq I,\quad 1\le |J'|\le t .
   $$
   They cover every support of size at most $t$. For the empty support any batch works. Since $ba\le\max(d,a)$ and $a\le10^5r_d^2$,
   $$
        |B|\le2b+t=O(d),\qquad
        \sum_{v\in B}\ell_v\le2ba+t^2=O(d+r_d^4).
   $$

2. **Retaining the position image.** For a child at $B$ use [products](../5_positions/3_batches.md#5_positions/3_batches::lem::products). In the current permutation image take the image of $H_B^\circ$ on $I$. Let $J\le K$ be its preimage under restriction to $I$. Compute $J$ by adjoining the restriction kernel to lifts of the generators, as in [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). This $J$ preserves $B$ and the retained complement. On the latter it induces exactly the position image of the child group $Y_B$. The assertion includes branches in which small complementary pieces of letter sets have been fixed. Use $J$ as the new $K$, even if some elements still move discarded positions. All further choices in [choose](#6_auxiliary/19_light::lem::choose) use the same hierarchy.

3. **One span answer per branch.** At an ordered pair of batches find a transporter of the subsets or reject. Split into the branches of [products](../5_positions/3_batches.md#5_positions/3_batches::lem::products). In a branch take $M^\circ\le M_B$ with identity local maps at every position. It acts faithfully on $B$. Recording the local maps at the source positions gives
   $$
                      [M_B:M^\circ]\le\prod_{v\in B}2^{\ell_v}.
   $$
   Indeed, for $g,g'$ with the same array the two maps in $g^{-1}g'$ cancel above each $i^g$. Thus $g^{-1}g'\in M^\circ$, which counts left cosets. For a **right** transversal use coset search with equality test $g(g')^{-1}\in M^\circ$, recording the subgroup generators as well.

   Move the target span back by the representative of each right coset. Apply the given subspace algorithm in $M^\circ$ with the original commuting algebra $C$ to the two spans generated by the full ambient complement. The total work per branch is
   $$
             2^{O(d+r_d^4)}\,2^{O(L(|B|))}N^{O(1)}
                                     =2^{O(L(d))}N^{O(1)}
   $$
   by [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb). Restore the representatives and merge by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). This is one coset because the group acts on the $C^\times$-orbits of subspaces. A different lift of a permutation has no effect on such an orbit. Pass the combined answer to [supports](#6_auxiliary/19_light::lem::supports) **once**. The transversal increases the work of this node only.

4. **How many children?** Write $D=|I|$. We have $\lambda_D=O(r_d)$ and $\ell_{\max}\le t$ throughout. Hence the row cost $\mathsf J(D,t,\ell_{\max})$ is $O(r_d^4)$. Counting ordered pairs of batches, at most $48^{|B|}$ branches per pair by [products](../5_positions/3_batches.md#5_positions/3_batches::lem::products) and the calls of [supports](#6_auxiliary/19_light::lem::supports) gives the bound
   $$
        m_I\le \bigl(|F^K|(D_0+1)^t\bigr)^2\,48^{|F|+t}\,2^{O(r_d^4)}
   $$
   for the total number $m_I$ of actual children. Here $(D_0+1)^t$ bounds the choices of $J'$ by a padded sorted list.

   For **every** child subgroup $J$, [choose](#6_auxiliary/19_light::lem::choose) gives
   $$
               m_I\,\Phi(J)^2\le 2^{O(|F|h(a)+r_d^4)}\,\Phi(K)^2.
   $$
   In the short case $F=E$ the orbit has size one and monotonicity suffices. Otherwise the batch contains a translate of $F$ and $J$ preserves it as a batch. We use $|B|\le |F|+t$ and
   $$
         Q(d,b)\le\binom{d+b}{b}\le\bigl(e(1+d/b)\bigr)^b
                            \le\bigl(e(1+2a)\bigr)^b .
   $$
   The first inequality pads a subset of size at most $b$ with repetitions of an extra symbol to give a multiset of size $b$. Also $d/b\le2a$ and $b\le|F|$. These give $\log Q(d,b)=O(|F|h(a))$. The factors $D_0^2$ and $(D_0+1)^{2t}$ use only $O(r_d^4)$ in the logarithm. The squared potential pays for both batch indices.

5. **The whole tree.** On a path the sum of $|F|h(a)$ is at most $\omega$ since each child loses a translate of $F$. At a full step $|F|\ge b\ge d/(2a)$, so $r_d^4=O(|F|)$ by $a=O(r_d^2)$ and $r_d^6=O(d)$. A short step deletes an entire width class. There are at most $10^5r_d^2$ such steps, with total overhead $O(r_d^6)=O(d)$. For all internal vertices of the path we obtain, by cancellation of the intermediate potentials,
   $$
       \prod_I m_I
       \le \frac{\Phi(R)^2}{\Phi(K_{\rm last})^2}\,
                  2^{O(\omega+d)}\le2^{O(\omega+d)}.
   $$
   This uses $\Phi(R)^2\le2^{582D_0}$ and $D_0\le\omega$. The depth is at most $D_0$. Apply [tree](../1_model/2_machine.md#1_model/2_machine::lem::tree) with equal shares to get $2^{O(\omega+d)}$ visits.

6. **Exactness and records.** Induct on the number of remaining positions. Use the exact answers of the smaller problems in [supports](#6_auxiliary/19_light::lem::supports), restoring the relation between the two parts of each branch there. Merge those branches. Use [exact](../5_positions/3_batches.md#5_positions/3_batches::prop::exact) on the outer table. The support threshold dominates $1,\log D$ and all local log orders, so $\Lambda_t=D$ by [width_cost](../5_positions/1_support.md#5_positions/1_support::def::width_cost). The intersections are internal by [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer). Generate distinct batches and their transporters by orbit search. There are at most $2^{2D_0}$ ordered pairs. All local work at one node is $2^{O(D_0+L(d))}N^{O(1)}$.

   Keep the hierarchy and compressed generators on the original positions, the actual subgroup on the retained fibers, the restricted ambient lifts, a basis of the coefficient algebra and the two vectors. All matrices act on subspaces of the original space over the original field. Take fresh bases and compress the lists before passing them on. This bounds each record by a fixed polynomial in the initial size independently of depth. Multiplying the cost per visit by the visit count proves the claim. $\blacksquare$

---

## The light case

<a id="6_auxiliary/19_light::def::light"></a>`def::light` << [def::widths](#6_auxiliary/19_light::def::widths), [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed)

**Definition (Light input).**
Fix an integer $u\ge\max(5,D_0)$ once. A light input has $a_i\le\lambda_u^2$ at every position in the notation of [widths](#6_auxiliary/19_light::def::widths). The position image can be arbitrary on the given positions. The coefficient algebra is any commuting algebra as in [mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed).

---

<a id="6_auxiliary/19_light::thm::light_transport"></a>`thm::light_transport` << [def::light](#6_auxiliary/19_light::def::light), [def::widths](#6_auxiliary/19_light::def::widths)

**Theorem (Light transport).**
One can compute the full transporter of a light input deterministically in $2^{O(\omega+u)}N^{O(1)}$ bit operations without external requests.

**Proof.**
Use $d=u$ in [mixed](#6_auxiliary/19_light::prop::mixed). The position image embeds in $S_u$ and so belongs to $\Gamma_u$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Both size hypotheses hold since $D_0\le u$ and $\lambda_u=r_u$. Use [span](18_algorithm.md#6_auxiliary/18_algorithm::lem::span) for $L(s)=s$. This choice works even for the nonscalar correcting algebras that occur in descendants. $\blacksquare$
