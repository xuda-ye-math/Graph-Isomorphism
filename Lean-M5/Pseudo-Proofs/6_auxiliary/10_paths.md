---
namespace: 6_auxiliary/10_paths
imports:
  - 1_forest.md
  - 2_tables.md
  - 6_projections.md
  - 7_descent.md
---

# Comparing paths of full matrix components

When both projections of an edge algebra are onto, the edge identifies its two endpoint algebras. Independent edge comparisons then leave a consistency condition around walks. We test the scalar part by an ordinary permutation action. At the first nonscalar discrepancy a short family of paths gives a smaller comparison.

## Edge equations and scalar choices

<a id="6_auxiliary/10_paths::def::edge"></a>`def::edge` << [6_auxiliary/7_descent::def::systems](7_descent.md#6_auxiliary/7_descent::def::systems)

**Definition (Full edge projections).**

Use the comparison of [systems](7_descent.md#6_auxiliary/7_descent::def::systems), writing it equivalently as
$$
                         x a p_h=b r_h y .
$$
The label group is $H\le S_s$ and $m=\dim_F W$. Use the primitive central idempotents $f_j$ of $B$ and $e_i$ of $A$ as two disjoint vertex sets. Put $x_{ji}=f_j x e_i$ and similarly for $y$. Assume every individual comparison succeeds with independent endpoint corrections for each $h$, both to the source and to the target. Thus the bipartite graph of nonzero components is $H$-invariant and the same for $x,y$.

We have renamed the left unit by its inverse in this equation. In the notation below all maps act on rows, so $U_e S_w$ means first cross the edge, then move its endpoint. If $c\in K_w$, the expression $U_e c$ means scalar multiplication at the **output**. For a map $S_w$ of field type $\sigma_{w,g}$ we have $c S_w=S_w\sigma_{w,g}(c)$. This is the only scalar commutation rule needed.

Suppose that on every edge the two projections of
$$
               \{(b_j,a_i)\in f_jB\times e_iA:
                                b_j x_{ji}=x_{ji}a_i\}
$$
are onto. Write $P_v$ for the natural row space over the center field $K_v$ of the matrix algebra at vertex $v$. We use both orientations of every edge.

---

<a id="6_auxiliary/10_paths::lem::edge"></a>`lem::edge` << [def::edge](#6_auxiliary/10_paths::def::edge)

**Lemma (Semilinear edge comparisons).**

An oriented edge $e:v\to w$ carries invertible semilinear maps $U_e:P_v\to P_w$ and $U'_e$ for the source and target. For a word $g$ in the generators of $H$ and their inverses, or a final identity-label transfer $*$ to the target, the component equation takes the form
$$
           U_e S_w=S_v U^{\rm dest}_{e^g}\lambda_{e,g}.
$$
Here the $S_v$ are invertible with prescribed field maps $\sigma_{v,g}:K_v\to K_{v^g}$, and $\lambda_{e,g}$ is a nonzero scalar applied on the right at $w^g$. For each source word $z$ representing the identity there are scalars $c_{v,z}$, one per vertex simultaneously on all incident edges, satisfying
$$
                     U_e c_{w,z}=c_{v,z}U_e\lambda_{e,z}.
$$

**Proof.**

1. **The graph of an isomorphism.** The kernel of either projection in [edge](#6_auxiliary/10_paths::def::edge) identifies with an ideal of the other simple matrix algebra. It cannot be the whole algebra since the component is nonzero. The two projections are isomorphisms. Also $b\mapsto b x_{ji}$ is injective, since a kernel element gives a pair $(b,0)$. Thus the matrix rank $p$ and field degree $\ell=[K_v:F]$ are constant on each connected component, and
   $$
              \dim_F(f_j W e_i)\ge\ell p^2,\qquad
              \sum_{\text{undirected edges}}\ell p^2\le m .
   $$
   The isomorphism on an edge first identifies the centers and then is implemented by [inner](7_descent.md#6_auxiliary/7_descent::lem::inner). Choose the resulting semilinear $U_e$, so $b_j U_e=U_e a_i$ is exactly the graph equation for $j\to i$. Use the inverse on the reverse edge. The target construction follows by individual identity-label transport. Implementers differ by a scalar since a commuting $F$-linear map first commutes with the center and then with every matrix unit.

2. **Actual words.** At each vertex implement conjugation by the original generator lifts by semilinear maps $s_{v,g}$. Use actual products on words, inverses on reversed steps and identity maps for $*$. The field motions compose genuinely on labels since lift defects are inner. The desired vertex maps are $a_v s_{v,g}$ or $b_v s_{v,g}$, ranging over all invertible maps of the required field type before imposing any edge condition.

   Take an individual passing pair $S_v^0,S_w^0$, obtained by pulling the target back by the specified lifts and applying [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) on the rectangle. Then $(S_v^0)^{-1}U_e S_w^0$ implements the destination graph isomorphism. Indeed the component equality carries each homogeneous endomorphism pair to the pair conjugated by the two endpoint maps.

   For example, write the passing physical maps at the two ends as $L$ and $R$, so that $x_{ji}R=L y_{j^g i^g}$ for a target pass. For $b x_{ji}=x_{ji}a$ we obtain

   $$
       (L^{-1}bL)y_{j^g i^g}
          = L^{-1} b x_{ji}R
          = y_{j^g i^g}(R^{-1}aR).
   $$

   Here $L^{-1},R^{-1}$ denote the reverse maps between the moved blocks. The semilinear $S_v^0,S_w^0$ implement exactly these two conjugations on matrix algebras. This explains the appearance of $(S_v^0)^{-1}$ at the start of the transported edge.

   Multiplying that equality by a homogeneous pair on its two sides gives this assertion, and the inverse transport gives surjectivity. Thus a unique post-scalar $\lambda_{e,g}$ gives the displayed equation. Any other passing pair is characterized by its two quotients with the fixed pair on the right lying in the source graph. This is precisely the same equation. For a reverse edge invert the entire transported edge map.

3. **Composition.** If $\theta_e$ denotes the field map of $U_e$, comparing field types gives
   $$
                  \theta_e\sigma_{w,g}
                    =\sigma_{v,g}\theta^{\rm dest}_{e^g}.
   $$
   Composing passing pairs gives the word law
   $$
              \lambda_{e,gh}
                  =\lambda_{e^g,h}\,\sigma_{w^g,h}(\lambda_{e,g}).
   $$

   Indeed in the product $U_e S_{w,g} S_{w^g,h}$ first substitute the $g$-equation, then move $\lambda_{e,g}$ through $S_{w^g,h}$, and finally substitute the $h$-equation at $e^g$. These two substitutions concern a single edge. They do not assume there is a simultaneous solution on the graph.

   For an identity word $z$ the actual lifted words $p_z,r_z$ are units of $A,B$. Choose their inverses as corrections, giving a simultaneous physical identity. All induced vertex conjugations are identities, so the endpoint maps are scalars $c_{v,z}$. These scalars satisfy all edge equations at once. The individual coefficients need not be functions of permutation labels. $\blacksquare$

---

## Shortening walks

<a id="6_auxiliary/10_paths::def::options"></a>`def::options` << [def::edge](#6_auxiliary/10_paths::def::edge)

**Definition (Walk products and options).**

For a walk $Q$ from $v$ to $w$ use the ordered product $U_Q$ and the product $V_{Q,g}$ of the destination edge maps including the post-scalars of [edge](#6_auxiliary/10_paths::lem::edge). A solution has $U_Q S_w=S_v V_{Q,g}$. For two walks with the same ordered endpoints,
$$
             U_Q=U_R c\quad\Longrightarrow\quad
                         V_{Q,g}=V_{R,g}\sigma_{w,g}(c).
$$
This relation is necessary in both directions under an invertible comparison, and holds on every identity word by the simultaneous scalars. Proportionality means equality up to a scalar of the entire semilinear map, including agreement of field types.

Fix a shortest path $C_{vw}$ on each connected ordered pair, empty on the diagonal. At step $k\ge1$, assume walks of length at most $k-1$ with common endpoints are proportional in each of the source and target, and the displayed transfer rule holds for all source words and $*$. The options for $(v,w)$ are

- $C_{vw}$ if its length is at most $k-1$,
- $C_{vz} e$ for each last edge $e:z\to w$ with distance from $v$ to $z$ at most $k-1$.

Use indices given by endpoints and the old-path marker or last edge. These indices form a genuine $H$-set even though the chosen paths may move to different shortest paths. Write $M_l$ and $M_l^{\rm dest}$ for the option maps.

For example, two distinct shortest paths to $z$ ending at the same vertex and followed by the same edge $z\to w$ give one last-edge index. Its chosen representative uses $C_{vz}$. The scalar lost in this choice must be transferred to the destination. The index alone does not record it.

---

<a id="6_auxiliary/10_paths::lem::shorten"></a>`lem::shorten` << [def::options](#6_auxiliary/10_paths::def::options)

**Lemma (Transfer of options).**

Under the preceding induction hypothesis there are unique post-scalars $\mu_{l,g}$ with
$$
   V_{l,g}=M_{l^g}^{\rm dest}\mu_{l,g},\qquad
   \mu_{l,gh}=\mu_{l^g,h}\sigma_{w^g,h}(\mu_{l,g}).
$$
Checking proportionality and the transfer rule on the options suffices for all walks of length at most $k$. In particular
$$
                      M_l c_{w,z}=c_{v,z}M_l\mu_{l,z}
$$
on an identity word $z$.

**Proof.**

For an old path use the induction hypothesis on the whole path. For a last-edge option use it on the prefix. Replacing the prefix by a proportional one with post-scalar $c$ multiplies the product by $\theta_e(c)$ and the transported product by $\sigma_{w,g}(\theta_e(c))$, by [edge](#6_auxiliary/10_paths::lem::edge). Every nonempty walk under consideration reduces this way to a last-edge option.

   In detail, after the first transport of a chosen option the map is $M_{l^g}\mu_{l,g}$. The underlying walk might differ from the chosen representative at $l^g$, but only on the old path or on the old prefix. The preceding substitution shows that the next transport gives

   $$
        V_{l^g,h}\,\sigma_{w^g,h}(\mu_{l,g})
          =M_{l^{gh}}^{\rm dest}\mu_{l^g,h}\,
                         \sigma_{w^g,h}(\mu_{l,g}).
   $$

   The edge composition law identifies the left side with $V_{l,gh}$. Cancelling the invertible destination map gives the claimed formula, also for a final $*$. On an identity word multiply the edge equations along the chosen option. The intermediate vertex scalars cancel, leaving $M_l c_{w,z}=c_{v,z} M_l\mu_{l,z}$. $\blacksquare$

---

<a id="6_auxiliary/10_paths::lem::scalar"></a>`lem::scalar` << [def::options](#6_auxiliary/10_paths::def::options)

**Lemma (The proportional case).**

If all source option families at step $k$ are proportional within each ordered pair, one can reject, return a non-full necessary marked-set transporter, or extend the induction hypothesis to length $k$. If this last outcome persists up to the number of vertices, every label passes the original comparison.

**Proof.**

1. **A genuine action on triples.** If some target family fails proportionality, reject by bijectivity on the families. Otherwise for options $l,n$ at the same endpoints record the scalar $c$ with $M_l=M_n c$ and its target counterpart. The transfer rule is
   $$
        (l,n,c)\longmapsto
        \bigl(l^g,n^g,\mu_{n,g}\sigma_{w,g}(c)\mu_{l,g}^{-1}\bigr).
   $$
   This composes on words by [shorten](#6_auxiliary/10_paths::lem::shorten). On identity words the two post-scalars are equal since the two maps have the same field type and the two endpoint scalars are shared. Thus the action on source triples factors through $H$ for every scalar $c$.

   To check the scalar in the rule, substitute $V_{l,g}=M_{l^g}^{\rm dest}\mu_{l,g}$ on both sides of $V_{l,g}=V_{n,g}\sigma_{w,g}(c)$ and divide by $\mu_{l,g}$. For the identity word $z$ the formula of [shorten](#6_auxiliary/10_paths::lem::shorten) reads

   $$
              \mu_{l,z}=c_{w,z}/\theta_l(c_{v,z}),
   $$

   where $\theta_l$ is the field map of $M_l$. It is independent of the option at these endpoints because all options are proportional. This explains why one can use a permutation-group transporter even though individual edge weights may depend on words.

   Pull the marked target triples back by the rule for $*$. Require transport of the marked source subset to the pulled-back subset. Test fullness on the identity to the target and on source generators to the source. If full, the rule holds for all source words and the final transfer. This proves the induction step by [shorten](#6_auxiliary/10_paths::lem::shorten). Otherwise return the necessary non-full condition.

2. **Size.** The stabilizer of two option indices acts on the scalar coordinate by a field automorphism and a multiplier. The field image has order at most $2^s$ by [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian). Its kernel acts through an abelian multiplier group of order at most $2^s$ by the same lemma on this permutation subgroup. Hence an orbit has size at most $2^{2s}$ times the number of ordered pairs of options. Search only the orbits of the marked and pulled-back triples. Use [tables](2_tables.md#6_auxiliary/2_tables::lem::tables) to solve the resulting marked-set problem.

3. **Completing the comparison.** The initial hypothesis at length zero is automatic. If the tests succeed to the number of vertices, fix a root in each component and choose any invertible root map of the required semilinear type. For a word $g$ followed by $*$ prescribe each other vertex map along the shortest path $C$ from the root by $U_C S_w=S_{\rm root} V_{C,g*}$.

   Explicitly $S_w=U_C^{-1}S_{\rm root}V_{C,g*}$. If another walk gives $U_Q=U_C c$, it gives $V_{Q,g*}=V_{C,g*}\sigma_{w,g*}(c)$. Substitution yields $U_Q S_w=U_C S_w\sigma_{w,g*}(c)=S_{\rm root}V_{Q,g*}$. Apply this with $Q$ the chosen path to a neighbor followed by its edge to $w$, and cancel the prefix.

   Field types agree by compatibility. A shortest path followed by one edge still has length at most the number of vertices. Its product and that of the chosen path to its endpoint are proportional, with their scalar relation preserved. They therefore give the same endpoint map. Every edge equation follows, and isolated vertices impose none. $\blacksquare$

---

## The first nonproportional family

<a id="6_auxiliary/10_paths::lem::pair"></a>`lem::pair` << [def::options](#6_auxiliary/10_paths::def::options)

**Lemma (A proper algebra on one transitive set).**

At the first step with nonproportional source options one can return a non-full necessary marked-set transporter or a compatible comparison table on one orbit of $t$ ordered pairs. In the latter case every pair has a proper first-endpoint kernel algebra, allowing singular endomorphisms, and at most $m/\sqrt t$ total option dimension over $F$. The first endpoint itself has $\ell p^2\le m/\sqrt t$.

**Proof.**

1. **Choosing the orientation.** At such endpoints $v,w$ the distance equals $k$. Otherwise an option of length less than $k$ is already proportional to the chosen path. For an option of length $k$ the distance to its penultimate vertex is $k-1$.

   Bipartite parity would give distance at most $k-2$ to $w$. Appending the reverse last edge to the chosen path to $w$ and comparing prefixes proves proportionality again. This contradiction gives the distance. Reversing the two walks preserves nonproportionality, also after shortening prefixes. Orient them so that $|w^H|\ge|v^H|$.

   More explicitly, the prefix $C_{vz}$ and the path $C_{vw}$ followed by $e^{-1}$ both have length at most $k-1$ in the putative shorter-distance case. Multiply their proportional products on the right by $U_e$. A scalar is changed by the field map of $U_e$, but proportionality is preserved. Thus every option would be proportional to $C_{vw}$.

2. **The table.** Use the orbit of $(v,w)$. For a movement labeled $h$ choose a word $g$ for it and impose, with fresh endpoint maps at this pair,
   $$
                       M_l S_w=S_v M'_{l^h}\mu_{l,g*}
                                      \quad\text{for every option }l .
   $$
   This is necessary with the same map at every occurrence of an original vertex for any fixed word. For source comparisons omit $*$ and use source destination maps. By [shorten](#6_auxiliary/10_paths::lem::shorten) the equations compose and invert on words. Replacing a word by another for the same label changes the passes only by the simultaneous endpoint scalars at an identity word.

   The final transfer has an inverse by reversing its data rule. A comparison followed by an inverse comparison cancels the final transfers and gives a source comparison. Composing once more with a passing comparison proves ternary closure. With equal starting pair this gives the subgroup-coset rule. Thus projected entries are well defined and compatible.

3. **The algebra and its cosets.** At the identity word take the unital algebra of linear endomorphism pairs $(a,b)$ with $M_l b=a M_l$ for all options. At the chosen pair its first projection is proper. Otherwise every matrix $a$ would commute with all $M_l M_n^{-1}$ by eliminating $b$. Commutation with the center and then the matrix units makes each such map scalar, a contradiction.

   Indeed $M_l b=a M_l$ and $M_n b=a M_n$ imply $a M_l M_n^{-1}=M_l M_n^{-1} a$. If the projection contains every $a$, apply this first to $a=cI$ for all $c\in K_v$. The relative map has trivial field motion. Applying it next to every matrix unit forces a scalar matrix. This proves the strictness for the linear algebra, which is needed even in small fields where strictness of a unit group alone could be hard to detect.

   A passing pair conjugates the two homogeneous algebras onto one another by substitution, since the linear endomorphisms commute with the output scalars. For a fixed word all passes are a source unit followed by any one pass. All units in the first projection lift by [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). Thus the allowed first maps form a unit coset for that word. If the dimensions of the source projections vary on this orbit, use them and the corresponding target dimensions as colors. This necessary condition cannot be full by transitivity. Otherwise every first projection is proper.

4. **Dimension.** The ranks and degrees are constant within this orbit. There are at most $\deg(w)$ options since the distance equals $k$. Vertices in the orbit of $w$ are on one bipartite side and their incident edge sets are disjoint. By [edge](#6_auxiliary/10_paths::lem::edge),
   $$
                    \deg(w)\ell p^2\le m/|w^H|
                         \le m/\sqrt t ,
           \qquad t\le|v^H|\,|w^H|\le |w^H|^2.
   $$
   Each option has $\ell p^2$ coordinates for a map of its prescribed semilinear type. This proves both bounds. $\blacksquare$

---

<a id="6_auxiliary/10_paths::thm::paths"></a>`thm::paths` << [def::edge](#6_auxiliary/10_paths::def::edge), [def::options](#6_auxiliary/10_paths::def::options), [6_auxiliary/1_forest::def::series](1_forest.md#6_auxiliary/1_forest::def::series)

**Theorem (Path comparison).**

Under full edge projections one can decide full success, reject, return a non-full restriction by marked sets, or produce the necessary path table of [pair](#6_auxiliary/10_paths::lem::pair). Fullness and specified movements of this table can be tested with witnesses in polynomial time per test. On a right translate of a subgroup fixing the pair and having a large alternating series, its entry is a single two-unit comparison over $F$ in dimension at most $m/\sqrt t$. Apart from exact entry requests the deterministic cost is $2^{O(s)}N^{O(1)}$.

**Proof.**

1. **Pulling back a movement.** Use [scalar](#6_auxiliary/10_paths::lem::scalar) and [pair](#6_auxiliary/10_paths::lem::pair). In the latter case write an entry on $G h_0$ with $G$ fixing both vertices. Choose any invertible maps $T_v,T_w$ of the types required for a fixed word for $h_0$. Pull the target family back to
   $$
                       N_l=T_v M'_{l^{h_0}}\mu_{l,h_0*}T_w^{-1}.
   $$
   The maps have the same types as $M_l$. Perfection makes the field motions of $G$ at both endpoints trivial. For a word $g$ in $G$ put $S_v=a T_v$, $S_w=b T_w$. The composition formula gives
   $$
                      a^{-1} M_l\mu_{l,g}^{-1} b=N_{l^g}
   $$
   with free invertible linear $a,b$ at the endpoints. The trivial subgroup already gives specified-label testing by [specified](2_tables.md#6_auxiliary/2_tables::lem::specified). For fullness test the identity to the target and every source generator at each pair to the source, using the source version of these equations.

   To verify the signs of the exponents, insert $\mu_{l,gh_0*}=\mu_{l^g,h_0*}\sigma_{w,h_0*}(\mu_{l,g})$ in the original equation. The last factor passes back through $T_w$ as $\mu_{l,g}$. Right multiplication by $T_w^{-1}$ now gives $M_l b=a N_{l^g}\mu_{l,g}$. The scalar commutes with the linear $b$, giving the equation above.

2. **Projectivity over the base field.** For each option take the $F$-space of maps of its fixed field type, allowing singular maps. Types are constant on $G$-orbits of options. Simultaneous left and right multiplications at the two endpoints give commuting coefficient algebras on the sum. Moving coordinate $l$ to $l^g$ and multiplying its value on the right by $\mu_{l,g}^{-1}$ commutes with both and composes on words.

   Choose fresh lifts of generators of $G$ from words. At each fixed vertex first correct the original system on the left in its simple block as in [rectangle](7_descent.md#6_auxiliary/7_descent::thm::rectangle), then use [signs](7_descent.md#6_auxiliary/7_descent::lem::signs). The lifts centralize their blocks and have only sign discrepancies there. For two vertices on the same side the corrections are independent. Use identity implementing maps at these fixed vertices.

   To check the change, correcting a physical lift and precomposing its implementing map by the same block unit just changes the free correction by the inverse. Changing the implementing map further by a scalar premultiplies a transported edge by the inverse starting scalar and postmultiplies by the ending scalar. Internal scalars cancel along paths. Both proportionality tests and the transfer rule are preserved, and the endpoint variables change bijectively.

   On any identity word the simultaneous scalars at $v,w$ from cancellation of the physical lifts are now signs. All field maps fix signs, so [shorten](#6_auxiliary/10_paths::lem::shorten) gives the same sign ratio for $\mu_{l,g}$ on every option. This is an $F$-scalar on the whole space. We have the required projective action and the dimension from [pair](#6_auxiliary/10_paths::lem::pair).

   In particular the identity-word multiplier on coordinate $l$ is $c_{w,z}/\theta_l(c_{v,z})=c_{w,z}/c_{v,z}$. Before the sign adjustment different options may have different field maps. Reducing just one coordinate to a projective action over its own center would not establish a projective action over $F$ on the direct sum.

3. **Cost.** Shortest paths, options and pairs of options at any step have polynomial total description length. There are at most as many steps as vertices. Evaluate words by circuits, using the edge and option composition laws. Scalar tests and semilinear matrix products use the explicit field bases. The marked-set bound of [scalar](#6_auxiliary/10_paths::lem::scalar) and the stated linear tests give the claimed complexity. $\blacksquare$
