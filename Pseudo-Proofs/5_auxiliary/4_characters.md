---
namespace: 5_auxiliary/4_characters
imports:
  - ../1_groups/1_presentations.md
  - ../2_algebra/1_fields.md
  - 1_forest.md
  - 2_tables.md
---

# Small representations with prescribed scalars

To turn projective word lifts into genuine actions we need a second representation with reciprocal multipliers. The regular representation of a covering group would use too many coordinates. We build the representation on an explicitly decomposed subgroup, then induce it through a controlled index.

## Extracting full wreath products

<a id="5_auxiliary/4_characters::lem::decomposition"></a>`lem::decomposition` << [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation), [5_auxiliary/1_forest::def::series](1_forest.md#5_auxiliary/1_forest::def::series)

**Lemma (An adapted subgroup).**

Every $G\le S_s$, $s\ge1$, has a subgroup $R$ of index $2^{O(s)}$ obtained from trivial groups by disjoint direct products and full imprimitive wreath products
$$
                         L^a\rtimes A_a,\qquad a\ge1024.
$$
The pure top permutes $a$ identical fibers. The decomposition, its adapted generators and their straight-line expressions in the generators of $G$ can be found deterministically in $2^{O(s)}N^{O(1)}$ bit operations.

**Proof.**

1. **A fixed tree.** Start with the local processing in [forest](1_forest.md#5_auxiliary/1_forest::thm::forest). Keep the resulting reduced tree. Perform its top scan, omitting the support splits. Kill a top action on $a$ children if its child width is at least $\sqrt a$. Otherwise take a top action of largest arity and group together all top actions with its kernel.

   Align the copies. For total child width $b\ge\sqrt a$ kill their common action. For $b<\sqrt a$ apply [narrow](1_forest.md#5_auxiliary/1_forest::lem::narrow) as in the forest proof. On every proper change restart the scan. These changes use normal subgroups. At each vertex the new local image is normal in the old one and hence either unchanged or trivial.

2. **Extraction.** An index-one narrow step gives an independent full wreath factor on $ab$ letters. The fiber coordinates come from actual transfers, so the forests on the fibers are identified. The local actions on one fiber agree with the previous ones there, since a descendant stabilizer fixes its fiber.

   Recurse on $L$ on one fiber with its inherited forest, and on the independent remainder. Replace $L$ by the resulting subgroup in every fiber. The remainder has fewer leaves and the fiber has fewer leaves than the extracted factor. Fixed leaves require only a trivial group.

   If the recursion on a fiber replaces $L$ by $L'$, keep the pure top unchanged and put the same $L'$ in each of the $a$ identified copies. The result is a subgroup because the pure top just permutes those copies. Its index in the extracted factor is $[L:L']^a$. Hence its log index is the sum of the $a$ replicated charges. We count these at the replicated vertices in the original tree below.

3. **Index.** A reduction on one fiber is replicated on every corresponding copy in the original tree. Count the replicated costs there. Every proper narrow change costs at most $\log(b!)=O(a)$ and kills at least one nontrivial local action in each of the $a$ fibers by [locate](1_forest.md#5_auxiliary/1_forest::lem::locate). These vertices are all distinct.

   In a wide change a leaf in a child subtree of width $w$ pays at most $(\log a)/b\le C/\sqrt w$, including a single top with $b=w$. The charged child sizes along one leaf at least double from bottom to top, by equal child sizes at each charged top. Thus all reductions, including the initial processing, cost $O(s)$ in log index.

4. **Generators.** At each extracted top use the pure three-cycles $(1\,2\,i)$ and recursively place generators on individual fibers. The full wreath structure proves membership of these explicit permutations. The total number is polynomial in $s$, by summing arities on the replicated tree.

   There are only polynomially many scans, since each successful reduction kills local actions and each extraction removes tops. Even an unsuccessful reduction enumerates at most $b!=2^{O(s)}$ choices. Use [words](2_tables.md#5_auxiliary/2_tables::lem::words) for compression and for expressions in either the original or the adapted generators. $\blacksquare$

---

## Central extensions of alternating groups

<a id="5_auxiliary/4_characters::def::character"></a>`def::character` << [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation), [2_algebra/1_fields::def::field_data](../2_algebra/1_fields.md#2_algebra/1_fields::def::field_data)

**Definition (Scalar query).**

Let $\theta:E\to G\le S_s$ be onto and let $\chi:\ker\theta\to F^\times$ be a homomorphism invariant under conjugation by $E$. The input specifies generators of $G$ with chosen lifts in $E$. A query supplies a product and inverse circuit in the lifts whose permutation is the identity and returns its value under $\chi$.

The quotient by $\ker\chi$ is a central extension with kernel identified with $\operatorname{im}\chi$. Enlarge it to a central extension $\widehat G$ by $F^\times$ by taking its product with $F^\times$ and dividing by all pairs $(c,c^{-1})$ for $c\in\operatorname{im}\chi$. The original quotient embeds. Hats on subgroups denote full preimages in this extension. All scalar adjustments are formal. For an identity permutation circuit, multiply the query answer on the unadjusted circuit by its accumulated scalar.

Why is the extension central? If $z\in\ker\theta$, the elements $z$ and $g^{-1}zg$ have the same character value. Their quotient belongs to $\ker\chi$. Thus each image of $z$ commutes with the quotient of $E$. In particular, two words with the same permutation differ in this quotient by one scalar. It is obtained by querying the first word times the inverse of the second. No list of all elements of $F^\times$ is required.

---

<a id="5_auxiliary/4_characters::lem::alternating"></a>`lem::alternating` << [def::character](#5_auxiliary/4_characters::def::character)

**Lemma (The natural alternating factor).**

For a natural $A_n$ with $n\ge1024$ the preimage $\widehat{A_n}$ has an $F$-representation of dimension at most $2^n$ taking each central scalar to that scalar. Matrices on the adapted lifts can be constructed in $2^{O(n)}$ field and circuit operations given the lifts of $(1\,2\,i)$.

**Proof.**

1. **Presentation.** The generators $x_i=(1\,2\,i)$, $3\le i\le n$, have defining relations $x_i^3=1$ and $(x_i x_j)^2=1$ for $i\ne j$. For the order bound induct from $n=3$. Put $z=x_n$. The subgroup generated on the first $n-1$ letters has order at most $(n-1)!/2$. Its right cosets have representatives among
   $$
                          1,\ z,\ z^{-1},\ z^{-1}x_i\quad(i<n).
   $$
   Indeed $z x_i=x_i^{-1}z^{-1}$. For the last representatives the remaining products reduce by
   $$
   \begin{aligned}
        z^{-1}x_i^2&=x_i z,\\
        z^{-1}x_i x_j&=x_j z x_i^{-1}
                    =x_j x_i^{-1} z^{-1}x_i\qquad(i\ne j,\ j<n),\\
        z^{-1}x_i z&=z x_i^{-1}=x_i^{-1} z^{-1}x_i .
   \end{aligned}
   $$
   These identities close the stated list of right cosets under multiplication by each generator. For instance $z^{-1}x_i x_j=z^{-1}x_j^{-1}x_i^{-1}=x_j z x_i^{-1}$ uses $(x_ix_j)^2=(x_jz)^2=1$. The generators have order dividing three, so the list is closed under their inverses as well. There are at most $n$ cosets. Induction gives order at most $n!/2$. The displayed permutations satisfy the relations and generate a transitive group containing $A_{n-1}$ in a point stabilizer, attaining this bound.

2. **Normalized lifts.** For a three-cycle $x$ take a lift $U$. Lifts of its centralizer commute with $U$. Their commutation scalar is multiplicative, trivial on the cycle and on the perfect alternating group on the remaining letters, which together generate the centralizer. Choose a lift $R_0$ of a permutation inverting $x$, using a swap on the triple and another on unused letters. Write
   $$
              U^3=u,\qquad R_0^{-1} U R_0=vU^{-1}.
   $$
   The scalar $v$ is independent of the inverter and $v^3=u^2$. Hence $X=(v/u)U$ has cube one and inverts under every such conjugation. The lift is unique, since the ratio of two choices has both square and cube one. It commutes with transport by conjugation in the sense that the transported lift is the normalized lift of the transported cycle.

   Write $X_i$ for the normalized lifts. For $i\ne j$ their product projects to an involution, so $(X_i X_j)^2$ is scalar. The subgroup fixing $1,2$ is transitive on the ordered pairs of distinct remaining letters. Uniqueness of normalized lifts thus gives the same scalar $\lambda$ for every such pair. Swapping $1,2$ and two spare letters inverts both cycles, giving

   $$
       \lambda=(X_i^{-1}X_j^{-1})^2=(X_jX_i)^{-2}=\lambda^{-1}.
   $$

   Centrality, the relations within the scalar group, $X_i^3=1$ and $(X_i X_j)^2=\lambda$ suffice. Indeed the abstract group with these relations maps onto the given preimage and is injective on the scalars. After killing the scalars both groups are $A_n$ by step 1, so the kernel of this surjection is trivial.

3. **Matrices.** For $\lambda=1$ let all $X_i$ act trivially on one dimension and let scalars act by multiplication. Otherwise the characteristic is odd. In a basis indexed by subsets $S$ of the $n$ letters, let $e_i$ toggle membership of $i$ with sign $(-1)^{|\{j\in S:j<i\}|}$. These involutions anticommute in distinct indices. Put
   $$
                  U_0=e_1-e_2,\qquad V_i=e_2-e_i,\qquad Z_i=U_0V_i/2.
   $$
   For distinct indices exactly one of the two toggles changes the sign of the other, proving anticommutation. Both differences square to $2I$ and $U_0V_i+V_iU_0=-2I$. Consequently

   $$
     U_0V_iU_0=-2(U_0+V_i),\qquad
     Z_i^2=-I-Z_i,\qquad Z_i^3=I .
   $$

   Since $U_0+V_i=e_1-e_i$, the same multiplication for $i\ne j$ gives
   $$
                Z_iZ_j=-(e_1-e_i)(e_2-e_j)/2 .
   $$
   These two differences anticommute and square to $2I$, so $(Z_i Z_j)^2=-I$. Sending $X_i$ to $Z_i$ and scalars to scalar matrices satisfies every relation. The values $u,v,\lambda$ come from identity permutation circuits. Undo the scalar adjustments to output the matrices of the supplied lifts. $\blacksquare$

---

## Assembly and induction

<a id="5_auxiliary/4_characters::thm::small"></a>`thm::small` << [def::character](#5_auxiliary/4_characters::def::character)

**Theorem (Prescribed scalar character).**

For $s\ge1$ there is a nonzero $F$-representation of $E$ of dimension $2^{O(s)}$ in which $z\in\ker\theta$ acts by $\chi(z)I$. The matrices on the supplied lifts can be found deterministically in $2^{O(s)}N^{O(1)}$ bit operations and scalar queries, excluding the work inside the queries. The total lengths of the queried circuits satisfy the same bound.

**Proof.**

1. **Direct products.** Use the subgroup $R$ of [decomposition](#5_auxiliary/4_characters::lem::decomposition) and the extension of [character](#5_auxiliary/4_characters::def::character). All factors in its construction are perfect, since extensions of perfect groups are perfect. The preimages of commuting perfect factors commute. Indeed their commutators are central, multiplicative in each variable and factor through the projected groups. On independent factors use the tensor product with each lift acting on its own tensor position. Changing the factorization of a lift only introduces scalars whose product is one.

2. **Wreath products.** In $L^a\rtimes A_a$ use a representation for the first coordinate preimage and one from [alternating](#5_auxiliary/4_characters::lem::alternating) for the pure top preimage. Transport the first representation to the other coordinates by lifts of pure top transfers. A top element fixing coordinate one centralizes that copy of $L$. Its lift commutes with the first preimage by perfection of $L$. Thus the transfers are independent of choice on this preimage.

   Tensor all $a$ coordinate spaces and the top space. The base acts on the coordinate spaces as in the first step. A top lift permutes the coordinate tensor positions and acts by its own matrix on the last space. These actions implement the required conjugations and agree on the intersection of the two preimages, namely the scalars. They therefore define a representation of the whole preimage.

   The trivial group uses one dimension with the scalar action. On $t\ge1$ letters the dimension is at most $2^{2(t-1)}$ by induction. The logarithms add for disjoint products. For the wreath product with fiber size $b$ the logarithm is at most $2a(b-1)+a\le2(ab-1)$.

3. **Word evaluation.** Choose lifts from the top down and compute matrices from the base up. For each pure top find transfer words by orbit search. Choose lifts on the first fiber and take actual conjugates of its entire lifted list for the other fibers. At disjoint products choose the lists independently. This makes the tensor identifications exact. To evaluate a lifted circuit above $R$, express its permutation in the adapted generators by [words](2_tables.md#5_auxiliary/2_tables::lem::words). The quotient of the given and reconstructed circuits has identity permutation. A scalar query corrects their matrices.

4. **Inducing to the original group.** Find representatives $t_i$ of $R t_i$ by orbit search with membership tests in $R$. Choose lifts $T_i$. On a direct sum of copies of the constructed space, a lift $u$ of $g$ takes copy $i$ to copy $j$ with $R t_i g=R t_j$, by the matrix for $T_i u T_j^{-1}$. This is a representation by telescoping. A central scalar acts by that scalar on every copy. Restrict along $E\to\widehat G$.

   Specifically, if $u$ sends copy $i$ to $j$ and $v$ sends $j$ to $k$, the two successive matrices are evaluated on

   $$
            (T_i u T_j^{-1})(T_j v T_k^{-1})=T_i(uv)T_k^{-1}.
   $$

   This verifies the multiplication law even when different words for an element have different lifts. At a kernel element $z\in\ker\theta$ the copy index is fixed and this expression for one step reduces to the central scalar $\chi(z)$.

   There are $2^{O(s)}$ copies and the original dimension on $R$ was $2^{O(s)}$. Straight-line circuits share multiplication and inversion gates. Adapted lists, coset searches, relation tests and matrix operations all take polynomial time in the explicit data, the index and the dimension, in addition to the construction of $R$. These estimates include all query lengths. $\blacksquare$

---

<a id="5_auxiliary/4_characters::cor::inverse"></a>`cor::inverse` << [def::character](#5_auxiliary/4_characters::def::character)

**Corollary (Cancelling a projective multiplier).**

For a projective action of $G\le S_s$ given by invertible matrices on its generators, there is a projective action of dimension $2^{O(s)}$ over the same field with inverse scalar multiplier. The tensor product is a genuine $G$-action, constructible in $2^{O(s)}N^{O(1)}$ deterministic bit operations.

**Proof.**

If $s=0$, adjoin one fixed letter. In dimension zero take the multiplier to be one and use a trivial one-dimensional action. Otherwise take $E$ generated by the pairs of permutations and chosen matrices. On the kernel use the reciprocal of the scalar of the matrix. Evaluate every query of [small](#5_auxiliary/4_characters::thm::small) by matrix products and inverses on the given space. The two actions of $E$ cancel on the kernel in their tensor product, proving the assertion including the cost. $\blacksquare$
