---
namespace: 5_positions/12_tree
imports:
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - 2_lifts.md
  - 5_frames.md
  - 9_named.md
  - 11_rows.md
---

# The tree for fixed names

Deleting an entire batch pays for all its center identifications. The cost of considering the elements of a batch occurs only at its own node. A successful node can also leave one problem with a restriction on the perfect subgroups of its label group.

<a id="5_positions/12_tree::def::tree"></a>`def::tree` << [5_positions/11_rows::def::batch](11_rows.md#5_positions/11_rows::def::batch), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named)

**Definition (Parameters of a frame tree).**
Use a group with active and passive positions as in [batch](11_rows.md#5_positions/11_rows::def::batch). On the active matrix actions assume
$$
    n_i\lceil\log Q_i\rceil\le\mathfrak r_0,\qquad
    \log|G_i|\le C n_i^2\log Q_i .
$$
Take $\mathfrak r_0\ge\max(3,\lceil\log(s+2)\rceil)$ and $1\le t\le\mathfrak r_0$ integral. Write
$$
   A=\sum_{i\ {\rm active}}u_i,\qquad
   e=\max(\{0\}\cup\{u_i:i\ {\rm active}\}),\qquad
   v=\mathfrak r_0(t+1),\qquad
   M_0=\max(1,2e,\lceil\sqrt{Av}\rceil).
$$
These numbers stay fixed inside one tree. A child keeps some of the active positions and all passive ones. Its **remaining mass** is the sum of $u_i$ over its still active positions.

If this mass is at most $M_0$, enumerate the actual image on the remaining active positions. Otherwise choose a seed by adding positions until their mass first reaches $M_0/2$. The mass of the seed lies between $M_0/2$ and $M_0$ since $e\le M_0/2$. Use every batch consisting of the seed and up to $4t$ other active positions. For each use all the rows in [batch](11_rows.md#5_positions/11_rows::def::batch). Complementary cyclic comparisons of [row](11_rows.md#5_positions/11_rows::thm::row) are the children.

---

<a id="5_positions/12_tree::def::gap"></a>`def::gap` << [def::tree](#5_positions/12_tree::def::tree), [5_positions/5_frames::def::linear_positions](5_frames.md#5_positions/5_frames::def::linear_positions)

**Definition (Restriction after a successful match).**
Use the matrix movement
$$
      g_{\rm act}(Y)=\sum_{i\ {\rm active}}
             \operatorname{mov}_{\mathbb F_{Q_i}^{\,n_i}}(\eta_i(Y_i)),
$$
where $Y_i$ is the projection to the $i$-th group. A residual group satisfies the gap if every nontrivial perfect subgroup acting trivially at all passive positions, including $P$, has $g_{\rm act}(Y)>4t$. A residual comparison keeps the same module and algebra, with this restriction on the label group.

---

<a id="5_positions/12_tree::lem::separation"></a>`lem::separation` << [def::gap](#5_positions/12_tree::def::gap), [5_positions/11_rows::def::rows](11_rows.md#5_positions/11_rows::def::rows), [5_positions/2_lifts::def::lifts](2_lifts.md#5_positions/2_lifts::def::lifts)

**Lemma (Separation on a common solution coset).**
At a nonterminal node intersect the answers to all batch conditions in the current label group. The result contains every solution. If it is $Sa$, every perfect $Y\le S$ trivial on the passive part with $g_{\rm act}(Y)\le4t$ fixes $xC$.

**Proof.**

1. **One covering batch.** Each condition is necessary by [row_image](11_rows.md#5_positions/11_rows::lem::row_image). In a nonempty intersection its homogeneous group $S$ satisfies all the corresponding source conditions. Indeed take differences of two successful labels in each batch. The preliminary affine choices of representatives cancel up to preserving units, and the family action of [rows](11_rows.md#5_positions/11_rows::def::rows) is genuine on submodules.

   At a position where $\eta_i(Y_i)$ is trivial the perfect image $Y_i$ lies in a central kernel and is trivial. Every other position contributes at least one to the movement. Hence the entire support lies in a batch $B$ of the specified family, and $Y\le H_1\cap K_B$ in the notation of [corrected](11_rows.md#5_positions/11_rows::lem::corrected) for this batch.

2. **Membership as operators.** For any $y_0\in Y$ and frame row $\xi$, the source condition gives
   $$
                        x s(y_0)\in x A_{\xi^{y_0}} .
   $$
   Pick an operator in this last algebra agreeing with $s(y_0)$ on $x$. Both operators commute literally with the $D_B^0$ lifts on $U$, since all row generators and $s(y_0)$ do by [corrected](11_rows.md#5_positions/11_rows::lem::corrected). Agreement on $x$ implies agreement on its $D_B^0$-span, all of $U$. As the rows are permuted, $s(Y)$ lies in every row algebra.

3. **Using the frame.** Work in $H_1\cap K_B$. Mark bases of the difference spaces and the annihilators of the fixed spaces of $Y$ in the batch matrices. These use at most $4t$ marks. Let $L$ be the stabilizer of this frame in that group. As in [frame_separation](5_frames.md#5_positions/5_frames::thm::frame_separation), the matrix images of $Y$ and $L$ commute. The common matrix kernel in $K_B$ is central. Commutation with a fixed element of $L$ therefore gives a homomorphism from the perfect $Y$ into that central kernel and is trivial. This proves actual commutation.

   For any subgroup of $L$ mapping onto a nonabelian simple group the common matrix kernel is killed. The quotient factors through one matrix projection by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images) and is detected by one of the extra tuples by [fourteen](5_frames.md#5_positions/5_frames::lem::fourteen). In this group the row stabilizers are precisely the $L_\xi$ of [rows](11_rows.md#5_positions/11_rows::def::rows). Apply [commuting_lifts](2_lifts.md#5_positions/2_lifts::lem::commuting_lifts) with the chosen frame and its extra tests to conclude $s(Y)\subseteq A_0^\times$. These units lift by [corrected](11_rows.md#5_positions/11_rows::lem::corrected). Thus each original label in $Y$ carries $x$ to itself up to a $C$-unit, proving the claim. $\blacksquare$

---

<a id="5_positions/12_tree::lem::residual"></a>`lem::residual` << [def::gap](#5_positions/12_tree::def::gap), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named)

**Lemma (One residual comparison).**
In [separation](#5_positions/12_tree::lem::separation) one can construct the join $K$ of the indicated perfect groups and a subgroup $J\le S$ with $S=KJ$ satisfying the gap. The remaining work on $Sa$ requires just one cyclic comparison on $J$ with target moved back by $a^{-1}$. Preparing this step costs $2^{O(v)}$ times a polynomial in the data.

**Proof.**

Take the kernel $S_0$ of the passive projection of $S$, and take its simultaneous image in the active matrix representations. Its kernel is central in $S_0$. On this image construct the join of all perfect subgroups of movement at most $4t$ by [frame_join](5_frames.md#5_positions/5_frames::lem::frame_join), with frames of length $4t$. Take the terminal derived subgroup of the preimage of that join.

Indeed each perfect subgroup downstairs lifts by the terminal derived subgroup of its own preimage. This maps onto the given perfect group with unchanged matrix movement. Hence the desired $K$ maps onto the entire join downstairs. It is perfect, and its quotient in the full preimage is solvable because the remaining kernel is central.

This proves that the construction gives exactly $K$. Normality in $S$ follows from invariance of the passive kernel and of all movement dimensions. Each mark, including its position, has $O(\mathfrak r_0)$ bits. For the join one needs only the frame stabilizer calculations, with $2^{O(v)}$ choices, and polynomial group work on the explicit domains.

Take a supplement $J$ with $K\cap J$ nilpotent by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Any perfect subgroup of $J$ violating the gap would be contained in this intersection, which is impossible. By [separation](#5_positions/12_tree::lem::separation) every element of $K$ preserves $xC$. Write a trial label as $kja$ for $k\in K,j\in J$. Its success depends just on $ja$. Thus adjoin $K$ to the successful source subgroup in $J$ and restore $a$ on the right. Nonemptiness and the complete answer coset are both preserved. $\blacksquare$

---

<a id="5_positions/12_tree::thm::frame_tree"></a>`thm::frame_tree` << [def::tree](#5_positions/12_tree::def::tree), [def::gap](#5_positions/12_tree::def::gap), [5_positions/9_named::def::named](9_named.md#5_positions/9_named::def::named)

**Theorem (Occurrences and local work in one tree).**
Let the initial prime dimension be $m>0$. At a node of dimension $m'$ with remaining active set $I$, take any nonnegative additive weights $c_i\ge2b_i$. A further fixed nonnegative weight $c_0$ may be carried along on the passive part. Put
$$
                            \Psi=(m')^2\,2^{c_0+\sum_{i\in I} c_i}.
$$
The sum of these weights over all positive nodes is at most
$$
                \Psi_{\rm root}\,2^{O(v+Av/M_0)} .
$$
There is at most one residual comparison per node with the same weight, outside the tree. At a node of mass at most $M_0$ use at most $2^{M_0}$ comparisons on the passive kernel instead. Outside the child, residual and passive comparisons the local work per node is $2^{O(M_0+te+v)}$ times a fixed polynomial in the explicit data.

**Proof.**

1. **The local list.** At a small-mass node enumerate the active image with lifts and for each right coset solve the translated problem in the kernel of this projection, identified on the passive domains. Restore and merge by [operations](9_named.md#5_positions/9_named::lem::operations). This also works with no active positions. Otherwise use the seed of [tree](#5_positions/12_tree::def::tree). There are at most $(s+1)^{4t}$ paddings.

   Each frame and its extra test have $O(v)$ bits, including the position names and choice of vector or covector. Thus there are $2^{O(v)}$ batches and ordered row pairs in total. Each batch has mass at most $M_0+4te$. Use [row](11_rows.md#5_positions/11_rows::thm::row) and [operations](9_named.md#5_positions/9_named::lem::operations) to compute and intersect the conditions. By [residual](#5_positions/12_tree::lem::residual) the last step is just one residual comparison if the intersection is nonempty.

2. **The children.** A child omits the entire batch. For one ordered pair the squared dimension sum is at most $5\cdot2^{2b(B)}(m')^2$ by [row](11_rows.md#5_positions/11_rows::thm::row). The removed weight exponent is at least $2b(B)$. Hence the sum of child weights per ordered pair is at most $5\Psi$. For the whole node the multiplier is $2^{O(v)}$. Every individual child has dimension at most its parent's dimension. Zero charges are decided at the parent.

3. **Depth.** Each complementary edge removes mass at least $M_0/2$. The depth is at most $2A/M_0$, and summing the level bounds gives the assertion, including the root and any adaptive calls. A terminal enumeration can have many choices, all at the leaf. A residual comparison is made on the same module and ends this direction of the current tree. Neither affects the branching count. Each comparison returns just one compressed coset or emptiness and a unit can be recovered by [operations](9_named.md#5_positions/9_named::lem::operations). $\blacksquare$
