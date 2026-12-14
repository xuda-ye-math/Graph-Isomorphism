---
namespace: 5_auxiliary/17_recursion
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/4_mass.md
  - 1_forest.md
  - 2_tables.md
---

# Counting the complete auxiliary recursion

A non-full comparison can both request smaller comparisons and force a later restriction of the original problem. These operations produce different children of the same computation. We count the cost of the two choices separately and keep the normalization forest whenever the letters do not change.

## The exact procedure

<a id="5_auxiliary/17_recursion::def::contract"></a>`def::contract` << [5_auxiliary/2_tables::def::pair](2_tables.md#5_auxiliary/2_tables::def::pair), [5_auxiliary/1_forest::def::normal](1_forest.md#5_auxiliary/1_forest::def::normal)

**Definition (Restriction contract).**

At a nontrivial group normalized with $\delta=1/12$, a restriction procedure may accept all labels, reject, or give a proper containing coset. Outside recursive requests it costs $2^{O(s)}N^{O(1)}$ bit operations with fixed exponents. For some absolute $c\ge1$, one invocation makes at most one of the following families of requests.

- **A smaller restriction.** One terminating restriction on the same normalized group with strictly smaller charged dimension.
- **Same letters.** Up to $b^c$ exact requests on subgroups of the current group on the same letters, each of charged dimension at most $m/b^{1/16}$ for a common integer $b\ge2$.
- **Fewer letters.** Up to $2^{cs}$ exact or restriction requests on groups on at most $3s/4$ letters in charged dimension at most $2^{cs}m$.

Here $m$ is the caller's dimension over its field. A new dimension is charged after multiplying by the degree of the new field over that field. Use explicit field data. Zero-dimensional comparisons are handled in the local work. Ordinary requests use fresh vectors, bases and compressed permutation generators with their lift matrices. Answers are compressed cosets.

A same-letter request may be on a right translate of a subgroup, with a promised empty or coset answer. In this case require a local conversion to an ordinary instance on each translate of a normalized subgroup, with the same dimension bound. It suffices for this conversion to work on normalized groups with the series of [series](1_forest.md#5_auxiliary/1_forest::def::series). Its work is included in the local cost per translate.

---

<a id="5_auxiliary/17_recursion::lem::exact"></a>`lem::exact` << [def::contract](#5_auxiliary/17_recursion::def::contract)

**Lemma (Using restrictions to obtain the entire coset).**

Under the restriction contract one can solve the exact vector problem on any permutation subgroup, including the translated requests. Along any path at a fixed degree $s$ the sum of log indices of all enumerated normalization splits is $O(s)$.

**Proof.**

1. **Normalization and continuation.** Start with [forest](1_forest.md#5_auxiliary/1_forest::thm::forest) on the given group, using $\delta=1/12$. Solve every right translate of the normalized subgroup. Trivial groups use [specified](2_tables.md#5_auxiliary/2_tables::lem::specified). For an ordinary problem on $K r$ use $K$ with target $y\rho(r)^{-1}$ and multiply the answer by $r$ on the right as in [pair](2_tables.md#5_auxiliary/2_tables::def::pair). Generator and representative lifts come from [words](2_tables.md#5_auxiliary/2_tables::lem::words).

   On the normalized branch invoke the restriction procedure. Rejection and full success are final on this branch. For a proper containing coset continue the original exact problem on just that coset. A continuation uses the original space, action and field of the enclosing exact problem. Only the subgroup and the translated target change.

   For example, if the necessary output on a normalized group $G$ is $Lr\subsetneq G$, the next exact problem has group $L$ and target $y\rho(r)^{-1}$. It retains the original $x$, both coefficient algebras, and the original lifts restricted to $L$. After solving it multiply its answer by $r$. The necessary condition has already excluded every other coset of $L$, so this step has one child independently of $[G:L]$.

2. **Subproblems.** For a same-letter probe copy the current forest. Passing to its subgroup is a supplied cut, so its index is not enumerated. If it is the same group, retain the normalized decomposition. Otherwise normalize on the copied forest. For a translated comparison requiring conversion, split into the normalized translates just obtained and convert separately there. Each resulting problem is ordinary on that very subgroup. Subsequent proper continuations can therefore translate the target directly. This conversion requires no second enumeration.

   The original continuation also uses a copy of the same forest. Only a decrease of degree starts a new forest. By [forest](1_forest.md#5_auxiliary/1_forest::thm::forest) all enumerated normalization indices on one fixed-degree path have total logarithm $O(s)$. For any restriction requested at a smaller degree it suffices to return the exact answer.

3. **Merging and termination.** When exact pieces form a nonempty union known to be a coset, choose one member $r$ and generate from each source subgroup and each representative times $r^{-1}$. This gives the translated union, a subgroup by the coset promise. Return it times $r$, compressing by [sift](../1_groups/1_presentations.md#1_groups/1_presentations::lem::sift). The promise for ordinary comparisons is [pair](2_tables.md#5_auxiliary/2_tables::def::pair). For the extra translated requests it is part of the contract.

   Indeed if the pieces are $L_j r_j$, then the union multiplied on the right by $r^{-1}$ is a subgroup $D$. It contains $r_j r^{-1}$ and all $L_j r_j r^{-1}$, hence contains $L_j$ as well. Conversely every member of $D$ has the form $a r_j r^{-1}$ with $a\in L_j$. This proves both inclusions and explains where the promise on the union is used.

   Along a chain of dependencies a fall in degree permits a fresh start. At fixed degree a proper continuation or strict normalization reduces the group. Within one group any further recursive probe decreases the positive charged dimension. Contract consecutive smaller restrictions before taking a continuation, as detailed below. These strict decreases give termination. Every retained coset is necessary, all normalized translates were considered, and the exact pieces are combined by union. Induction gives the claim. $\blacksquare$

---

## The tree bound

<a id="5_auxiliary/17_recursion::lem::count"></a>`lem::count` << [def::contract](#5_auxiliary/17_recursion::def::contract), [1_groups/4_mass::def::mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass)

**Lemma (A uniform number of visits).**

Let $s_0,m_0\ge1$ be the initial degree and dimension. Including the restrictions inside each exact request, the number of visits in [exact](#5_auxiliary/17_recursion::lem::exact) is at most $2^{O(s_0)}m_0^{O(1)}$ up to a polynomial factor in $s_0$.

**Proof.**

1. **Contracting chains.** Contract successive smaller restrictions into a single invocation of a restriction procedure. Each intermediate member returns the final answer immediately, with no exact-solver continuation of its own. The enclosing exact solver alone resumes. In the resulting tree all probes of the final restriction are children, even if their answers are used sequentially. Its proper continuation, when needed, is another child. We may count a normalization as one split by the product of its enumerated indices.

   To visualize this counting convention, suppose a restriction on dimension $m$ is answered by a restriction on dimension $m'<m$. The latter asks for two exact computations and then excludes some labels of the original group. If the enclosing exact computation now continues on the surviving labels, the contracted node has **three** children. Two are the exact requests. The third is the continuation on dimension $m$. A path into one of the two requests cannot later take that third edge. The cost of all three children is still counted.

2. **Dimension along one path.** For an initial field $F_0$ charge the current dimension by
   $$
             M=(\text{dimension over the current field})
                     \prod(\text{extension degrees from }F_0).
   $$
   The product is along the chosen path only. At fixed degree $M$ never increases. A same-letter probe decreases it by a factor at least $b^{1/16}$. A continuation retains the dimension of the enclosing problem before any contracted restrictions. A degree decrease at $s$ may increase $M$ by at most $2^{cs}$.

   The sum of the successive degrees at fresh forest starts is at most $4s_0$ since each new degree is at most three quarters of the preceding one. Thus along any path
   $$
                     M\le M_*:=m_0\,2^{4cs_0},\qquad
                     \prod_{\text{same-letter probes}} b^{1/16}\le M_* .
   $$
   The second inequality uses $M\ge1$. Every contracted chain has at most $M_*$ steps since its own dimension strictly decreases in this accounting.

   To derive the product inequality, let $s_j$ be the degrees at which a fresh forest starts. Write $b_e$ for the parameter of each contracted same-letter probe edge $e$ on the path. Telescoping all dimension changes gives

   $$
       1\le M_{\rm end}
          \le \frac{m_0\,2^{c\sum_j s_j}}{\prod_e b_e^{1/16}},
       \qquad
       \sum_j s_j\le s_0\sum_{j\ge0}(3/4)^j=4s_0.
   $$

   In particular $\sum_e\log b_e\le16\log M_*$. A continuation from a contracted node keeps the enclosing dimension on its own path. It cannot cancel a dimension saving on a different path.

3. **Subgroups.** At one degree all changes on the path are by subgroups. By [size](../1_groups/4_mass.md#1_groups/4_mass::lem::size) the integral mass starts at most $10s$ and drops by at least one at every strict inclusion. The degree-one case is trivial. Thus there are $O(s_0)$ strict inclusions across all stages, including all proper continuations. The normalization indices cost separately $O(s_0)$ bits by [exact](#5_auxiliary/17_recursion::lem::exact).

4. **Weights of leaves.** Start with weight one. Divide equally at normalization splits. At an invocation with both probes and a continuation give half the weight to each kind of child, then divide the probe weight equally among the probes. For only one kind of child give it all the weight. Every choice between kinds costs at most one bit. Along a path such choices are bounded by the number of continuations and probe edges taken. This is $O(s_0+\log M_*)$, since each same-letter probe has $b\ge2$ and each degree drop is strict.

   For a same-letter edge the extra cost of selecting the probe among its siblings is at most $c\log b_e$ bits. In total this is at most $16c\log M_*$. A degree-decreasing probe costs at most $cs_j$ extra bits at that degree, hence at most $4cs_0$ in all. Including normalization and the choices between kinds, every leaf weighs at least $2^{-O(s_0)}m_0^{-O(1)}$.

   The weights of the leaves sum to one by conservation at each vertex. This bounds the number of leaves by $2^{O(s_0)}m_0^{O(1)}$. The contracted depth is polynomial in $s_0+\log M_*$ by the same decreases, with each normalization represented by one split. Every vertex lies on a root-to-leaf path, so the number of vertices is at most the number of leaves times one plus the maximum depth. Restoring the smaller restriction chains multiplies this by at most $1+M_*$. This proves the bound. $\blacksquare$

---

<a id="5_auxiliary/17_recursion::thm::recursion"></a>`thm::recursion` << [def::contract](#5_auxiliary/17_recursion::def::contract)

**Theorem (Uniform auxiliary recursion).**

A uniform deterministic procedure satisfying the restriction contract yields an exact algorithm of bit cost
$$
                             2^{O(s)}N^{O(1)}
$$
on arbitrary permutation subgroups on $s$ letters.

**Proof.**

Use [exact](#5_auxiliary/17_recursion::lem::exact) and [count](#5_auxiliary/17_recursion::lem::count). At each recursive boundary store the vectors, two bases of at most dimension-squared matrices, and lift matrices on compressed permutation generators. These data and the compressed answers have lengths bounded by a fixed polynomial in $s_0,M_*$ and the initial field data. The characteristic is unchanged. The absolute degree of a current field is bounded by $M_*$ times the initial degree. Refresh the coordinates by [refresh](2_tables.md#5_auxiliary/2_tables::lem::refresh) at each step. This never requires embeddings between distinct branches.

The use of a fresh representation at a recursive boundary is essential to this bit estimate. For example, a temporary tensor product used to obtain a smaller vector problem does not have to be reconstructed by its callee. The new basis, the values of the vectors, and the matrices of the operators in that basis specify the entire new problem. Keeping a tower of expressions for earlier matrix entries would not by itself give the stated uniform bound.

Local temporary spaces and the conversion of translated entries use the local bound and need not cross the recursive boundary. Thus the cost per visit, including polynomial dependence on returned lists and the construction of the normalization, is bounded by $2^{O(s_0)}$ times a fixed polynomial in the original input. Multiplying by the visit bound preserves that form. Dimension zero and the empty or singleton permutation domain require only direct tests. $\blacksquare$
