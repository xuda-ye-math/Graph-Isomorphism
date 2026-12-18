---
namespace: 5_positions/16_iteration
imports:
  - ../2_groups/1_presentations.md
  - 9_named.md
  - 10_kernels.md
  - 12_tree.md
  - 13_products.md
  - 14_passive.md
  - 15_actions.md
---

# Iteration on the inherited widths

The number of changes of product now grows with the size of a position. We count all nodes before multiplying by a bound for the local work at a node. The estimate uses a decreasing quadratic weight, and it uses the inherited dimensions to keep the price of the already passive positions.

<a id="5_positions/16_iteration::def::iteration"></a>`def::iteration` << [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [5_positions/12_tree::def::tree](12_tree.md#5_positions/12_tree::def::tree), [5_positions/15_actions::def::pair](15_actions.md#5_positions/15_actions::def::pair)

**Definition (The levels).**
Start with the matrix input of [named](9_named.md#5_positions/9_named::def::named) in characteristic $p$, using the same faithful inclusion for $\psi_i,\eta_i$ at each position. All listed positions are active and only the original solvable permutation group is passive. Fix
$$
      W=\sum_{i=1}^s a_i\lceil\log q_i\rceil,\qquad
      \mathfrak r=\max\bigl(\{3,\lceil\log(s+2)\rceil\}\cup
                                  \{a_i\lceil\log q_i\rceil:1\le i\le s\}\bigr).
$$
Choose a fixed integer $t$ at least twice the contraction constant $C$ in [two](15_actions.md#5_positions/15_actions::thm::two). Take the bounded range of $\mathfrak r$ large enough to include $t$ and all exceptions in [pair](15_actions.md#5_positions/15_actions::def::pair). For this range enumerate the active image, since $\sum_i\log|G_i|\le\mathfrak r W=O(W)$. In each coset use [sections](14_passive.md#5_positions/14_passive::lem::sections) on the solvable kernel. For larger $\mathfrak r$ put $k=\lceil\log\mathfrak r\rceil$.

At level $j<k$ an invocation starts one tree of [tree](12_tree.md#5_positions/12_tree::def::tree). Its complementary children stay in that tree. An enumeration terminal uses the small-section algorithm. At each residual comparison use [two](15_actions.md#5_positions/15_actions::thm::two), one change of product as described below. Its resulting comparisons start invocations at level $j+1$. At level $k$ use direct enumeration on the active positions followed by the small-section algorithm.

Write $W_c$ for the sum of the inherited widths of the surviving active positions and of the widths of **all** passive listed positions accumulated so far. The original solvable permutation group contributes no width. Keep $U_c=\sum_{i\ {\rm active}}n_i^2\log Q_i$ on the second representations.

---

<a id="5_positions/16_iteration::lem::level"></a>`lem::level` << [def::iteration](#5_positions/16_iteration::def::iteration), [5_positions/10_kernels::def::image](10_kernels.md#5_positions/10_kernels::def::image), [5_positions/14_passive::def::small](14_passive.md#5_positions/14_passive::def::small)

**Lemma (The data and cost of one change).**
At entry to every level $j$ and at every node there,
$$
 \begin{aligned}
      W_c&\le W,\qquad U_c\le 2^{-j}\mathfrak r W,\qquad
                       \sum_{i\ {\rm active}}\log|\ker\psi_i|
                                =O(W/\sqrt{\mathfrak r}),\\
      n_i\lceil\log Q_i\rceil&\le C_1 w_i,\quad
      \log|G_i|\le C_1 n_i^2\log Q_i,\quad b_i\le C_1 w_i .
 \end{aligned}
$$
The passive projection is a subgroup on the original solvable domain and positions satisfying the individual smallness and order bounds of [small](14_passive.md#5_positions/14_passive::def::small) with the original $\mathfrak r$. For a separate terminal call the parameter can be enlarged by an absolute factor to include the logarithm of the accumulated position count. From a single node of prime dimension $m$ the residual step sends comparisons of total prime dimension at most $2^{O(W/\sqrt{\mathfrak r})}m$ to the next level. Their $W_c$ does not increase.

**Proof.**

1. **Initial terms and deletion.** Initially $U_c\le\mathfrak r W$ and the first kernels are trivial. The bound for $b_i$ is the matrix-power estimate of [product_change](13_products.md#5_positions/13_products::thm::product_change). A complementary edge removes precisely the batch from the active list, decreasing $W_c$ by its full inherited width. All the estimates persist on a restriction of the label group. Since $W\le s\mathfrak r$ and every listed width is positive, the log position count is $O(\mathfrak r)$. A single $\mathfrak r_0=C_0\mathfrak r$ with fixed integer $C_0$ suffices for all these trees.

   For each separate terminal calculation on the accumulated passive list use
   $$
      \mathfrak r_{\rm pass}=\max(\mathfrak r,\lceil\log(W+2)\rceil)
                                =O(\mathfrak r).
   $$
   Its position count is at most $W$. Increasing the parameter preserves both inequalities in [small](14_passive.md#5_positions/14_passive::def::small), and $\mathfrak r_{\rm pass}^2=O(\mathfrak r^2)$. Keep the original threshold $B_\star$ for all active changes and their contraction estimates.

2. **Changing the group.** At a residual call take its actual passive projection as $P_0$. By [sections](14_passive.md#5_positions/14_passive::lem::sections) this is small. The gap holds in the kernel of that projection by [residual](12_tree.md#5_positions/12_tree::lem::residual). Apply [two](15_actions.md#5_positions/15_actions::thm::two) to the residual group. Its new passive images on $M_{0,i}$ have widths at most $\mathfrak r$ and the required small-section order bound by [split](15_actions.md#5_positions/15_actions::lem::split).

   Keep the old passive positions as well. The disjoint-summand inequality of [two](15_actions.md#5_positions/15_actions::thm::two) shows that $W_c$ cannot increase. The other inequalities there supply the listed bounds with the same $C_1$ each time. For $U_c$ they give a factor at most $C/t\le1/2$. This is an estimate on the second representations, whereas the decrease in $W_c$ uses the first.

3. **The actual comparisons.** Traverse the cosets of $H_0$ from [two](15_actions.md#5_positions/15_actions::thm::two) in the residual group, translating the target for each. The number of translates is at most $2^{O(W/\sqrt{\mathfrak r})}$. The quotient there satisfies [image](10_kernels.md#5_positions/10_kernels::def::image) with
   $$
           M=|N_1/D|\le 2^{z+O(W_a/\sqrt{\mathfrak r})}
                              \le 2^{O(W/\sqrt{\mathfrak r})}.
   $$
   Apply [kernel](10_kernels.md#5_positions/10_kernels::thm::kernel) and inflate each image call under
   $$
               P'_0\times\prod_j G'_j\longrightarrow P'_0\times\prod_j T_j.
   $$
   Here $P'_0$ remains on the actual accumulated domains, with all its correlations. A lifted group is just a subgroup of the required product. Use the inflated projective action there. Its answer projects to the image group, and the kernel procedure restores the earlier labels. Adding the $M^3m$ bounds over all translates proves the assertion. $\blacksquare$

---

<a id="5_positions/16_iteration::lem::count"></a>`lem::count` << [def::iteration](#5_positions/16_iteration::def::iteration)

**Lemma (All invocation and frame occurrences).**
From a comparison of prime dimension $m_0>0$ the total number of positive nodes through level $k$ and the square of the prime dimension of any such node are at most
$$
                           m_0^2\,2^{O(W+\mathfrak r^2)} .
$$

**Proof.**

1. **Inside a tree.** Use node weight $\Psi=m^2 2^{c W_c}$ for a fixed $c\ge2C_1$ from [level](#5_positions/16_iteration::lem::level). The passive contribution is constant in each tree. Since $2b_i\le c w_i$ the hypotheses on weights in [frame_tree](12_tree.md#5_positions/12_tree::thm::frame_tree) are satisfied. At level $j$ the frame parameters obey
   $$
               A=O(2^{-j}\mathfrak r W),\qquad e=O(\mathfrak r^2),
                         \qquad v=O(\mathfrak r).
   $$
   The first bound uses $1\le n_i^2\log Q_i$ at every active position, also when its group is trivial. By the choice of $M_0$ the total node weight of the invocation divided by its entry weight is at most
   $$
              2^{O(v+Av/M_0)}
                   \le 2^{O(\mathfrak r+2^{-j/2}\mathfrak r\sqrt W)} .
   $$
   This includes the root, so a residual call at that root is paid for as well.

2. **Between trees.** By [level](#5_positions/16_iteration::lem::level) at a node of weight $\Psi$ the sum of entry weights sent to the next level is at most $2^{O(W/\sqrt{\mathfrak r})}\Psi$. Here the sum of squares of dimensions is at most the square of their sum and the new widths are charged separately in each summand. Sum first over the current trees and then use this multiplier. It does not depend on $m$.

3. **Total growth.** The logarithm of the product of these bounds through $k$ levels is at most
   $$
           O\left(k\mathfrak r+
             \mathfrak r\sqrt W\sum_{j<k}2^{-j/2}
                    +\frac{kW}{\sqrt{\mathfrak r}}\right)
                            =O(W+\mathfrak r^2).
   $$
   Indeed the series is geometric, $k=O(\sqrt{\mathfrak r})$ and $2\mathfrak r\sqrt W\le\mathfrak r^2+W$. Adding the level totals costs at most another factor $k+1$. The root weight is $m_0^2 2^{cW}$. Every positive node weighs at least one and at least its squared dimension. This proves both assertions. $\blacksquare$

---

<a id="5_positions/16_iteration::thm::named_transport"></a>`thm::named_transport` << [def::iteration](#5_positions/16_iteration::def::iteration), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named)

**Theorem (Cyclic transport on named matrix positions).**
Let $P$ be a solvable permutation group, $G_i\le\operatorname{GL}_{a_i}(q_i)$ listed groups on individually fixed positions and $H\le P\times\prod_i G_i$ given by joint generators. Suppose all $q_i$ and the coefficient field have the same characteristic $p$. Given just the projective action of $H$ and the commuting algebra of [named](9_named.md#5_positions/9_named::def::named), the entire transporter
$$
                       \{g\in H:(xC)\rho(g)=yC\}
$$
can be computed in $2^{O(W+\mathfrak r^2)}N^{O(1)}$ deterministic bit operations with [iteration](#5_positions/16_iteration::def::iteration). On success it includes a representative, source generators and a correcting unit for that representative.

**Proof.**

1. **Termination and correctness.** The bounded range and the zero cases were handled in [iteration](#5_positions/16_iteration::def::iteration) and [named](9_named.md#5_positions/9_named::def::named). Otherwise complementary edges decrease active mass and changes strictly increase the bounded level. In a small-mass terminal enumerate the remaining active image. The kernel on its passive domains satisfies [passive](14_passive.md#5_positions/14_passive::thm::passive) by [level](#5_positions/16_iteration::lem::level). At the final level $U_c\le W$, so enumerating the active image costs just $2^{O(W)}$ trials by [level](#5_positions/16_iteration::lem::level). Apply the same passive solver. The proofs of [frame_tree](12_tree.md#5_positions/12_tree::thm::frame_tree) and [level](#5_positions/16_iteration::lem::level) now give correctness by induction, including the preimages and coset merges.

2. **Length of a node.** There are at most $W$ current listed domains of individual size at most $2^{O(\mathfrak r^2)}$, along with the original solvable domain. Use regular actions for the lists and compression by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) on their disjoint union. Each generator receives its own matrix, evaluated using a membership program in the preceding presentation. Save the lifts, restriction maps and previous representatives at that parent. In particular the description of a child group does not contain a history of products of such programs.

   For positive prime dimension $m$, write the field in a prime basis with multiplication table. Its degree and the matrix dimension are each at most $m$. Actions, algebra bases, vectors and all transformations to and from the current coordinates are polynomial in these quantities and the permutation data. At a central split, [eigenvalues](10_kernels.md#5_positions/10_kernels::lem::eigenvalues) adds degree at most $M^2$ locally and [level](#5_positions/16_iteration::lem::level) bounds $M$. By [count](#5_positions/16_iteration::lem::count) every node and these local calculations have size at most $2^{O(W+\mathfrak r^2)}N^{O(1)}$, since the initial $W,m_0,p$ are bounded by a fixed polynomial in $N$. This is a fresh bound in the original parameters at every node.

3. **Bit cost.** In a frame tree $M_0=O(\mathfrak r^2+\mathfrak r\sqrt W)$, $te=O(\mathfrak r^2)$ and $v=O(\mathfrak r)$. Thus the local group work, all small-mass and final enumerations, the change of groups and the complete passive solver fit $2^{O(W+\mathfrak r^2)}N^{O(1)}$ per node. Multiply by [count](#5_positions/16_iteration::lem::count). Only the fixed eight levels inside [passive](14_passive.md#5_positions/14_passive::thm::passive) used composition of a fixed number of polynomial bounds. In the present iteration all node computations use the fresh data in step 2. Recover the representative's unit on the original module by [operations](9_named.md#5_positions/9_named::lem::operations). $\blacksquare$

---

<a id="5_positions/16_iteration::cor::subspace"></a>`cor::subspace` << [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named), [def::iteration](#5_positions/16_iteration::def::iteration)

**Corollary (Ordinary transport on named positions).**
Under the same matrix and characteristic hypotheses, the entire transporter of two explicit subspaces for the projective action is computable with the same bound.

**Proof.**
Apply [stack](9_named.md#5_positions/9_named::lem::stack) and [named_transport](#5_positions/16_iteration::thm::named_transport). The rank and incoming prime dimension are at most polynomial in $N$. Stacking changes neither the position widths nor the group. The subgroup and representative already have the required meaning on the original module. $\blacksquare$
