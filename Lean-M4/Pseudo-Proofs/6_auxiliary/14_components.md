---
namespace: 6_auxiliary/14_components
imports:
  - 10_paths.md
  - 11_batches.md
  - 12_subfields.md
  - 13_synchronization.md
  - 1_forest.md
  - 2_tables.md
  - 7_descent.md
---

# Comparing two normalizing systems

The two unit systems may share a permutation label. Their corrections act on the right and the left of a common vector. We first allow independent corrections for each rectangle. When these comparisons all pass, the missing condition is agreement at repeated endpoints. A proper endpoint algebra or a nonproportional path family supplies the necessary simultaneous tests.

## Outputs and allowed requests

<a id="6_auxiliary/14_components::def::component"></a>`def::component` << [6_auxiliary/7_descent::def::systems](7_descent.md#6_auxiliary/7_descent::def::systems), [6_auxiliary/1_forest::def::series](1_forest.md#6_auxiliary/1_forest::def::series)

**Definition (Comparison on a charged subspace).**

Use [systems](7_descent.md#6_auxiliary/7_descent::def::systems) on $W$. Let $s\ge1$ and let $H\le S_s$ be a direct product on three disjoint parts each with between $s/4$ and $s/2$ letters and a large alternating series, allowing trivial factors. Let $V\le W$ be an $F$-linear subspace stable under right $A$ and left $B$, with
$$
            r_h^{-1} V p_h=V,\qquad
            m=\dim_F V\ge\max(\dim_F A,\dim_F B).
$$
Use this $m$ for all charges, even when $W$ is larger. For $x,y\in V$ compare
$$
                  x a p_h=b r_h y,\qquad a\in A^\times,\quad b\in B^\times.
$$
Write $\Pi_A=\{(h,a p_h):h\in H,\ a\in A^\times\}$ and similarly $\Pi_B$ with $b r_h$.

A side restriction on $A$ gives a subgroup of $\Pi_A$ projecting onto $H$ and a right coset with representative over the identity. They contain the right-side pairs of all source and target solutions respectively. Its kernel is $A_1^\times$ for an explicit proper unital subalgebra $A_1<A$ normalized by the matrices of the subgroup. Give lifts over the generators and the identity target representative. Use the same definition on $B$. This output retains actual pairs and can therefore be used when additional constraints remain.

Keep track of two different kinds of progress. A proper coset of labels excludes at least one permutation and can be handed to a solver for labels. A side restriction may leave **every** permutation available. Its progress is a strict drop of the dimension of an algebra. The promise to retain the actual matrices is what permits reuse of this restriction in another equation.

---

<a id="6_auxiliary/14_components::def::requests"></a>`def::requests` << [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair), [6_auxiliary/1_forest::def::series](1_forest.md#6_auxiliary/1_forest::def::series)

**Definition (Four types of request).**

With $s$ letters, group $H$, base field $F$ and dimension budget $m$, allow at most one of the following families. Measure dimensions over $F$, including extension degrees. Exact requests return the entire projected coset or emptiness. A non-full restriction suffices only where explicitly specified.

- **Single.** One known non-full vector restriction on $H$ in dimension at most $m$ over $F$.
- **Orbit.** For one $t\ge2$, at most $t^2$ exact comparisons on right translates of stabilizers of index $t$ in $H$. For any further right translate of a subgroup of the stabilizer having a large alternating series, the entry must reduce to one projective vector problem over $F$ in dimension at most $m/\sqrt t$.
- **Many smaller spaces.** For one $b\ge2^{Cs}$, at most $b^3$ exact two-unit requests on subgroups of $H$ in dimension at most $m/b^{1/16}$. The threshold constant $C$ may be required to exceed any fixed lower bound.
- **Fewer letters.** At most $2^{O(s)}$ requests on groups on at most $3s/4$ letters in dimension at most $2^{O(s)}m$. In this comparison these requests are exact.

Only rejection or a proper containing coset can require recursion. A single request may reach dimension $m$ here. Its use in the final restriction procedure will be inside a space that has already undergone a strict decrease.

---

<a id="6_auxiliary/14_components::lem::padded"></a>`lem::padded` << [def::requests](#6_auxiliary/14_components::def::requests)

**Lemma (Charging the pair expansion directly).**

Let $s\ge1$. Suppose an input of dimension allowance $m$ gives $v$ original leaves of common cost $w_0$, then $v'$ leaves after pairing. At a failed level with $b$ parents, let $d'$ be the dimension of any request. Assume
$
 \begin{aligned}
   v w_0^2&\le 2^{3s+1}m^2,& v'&\le v^2,& b^7&\le (v')^8,\\
   d'&\le 2^{18990s+9}w_0,& b&\ge 2^{121607s}.
 \end{aligned}
$
Even if each ordered parent pair reserves $2^{2s}$ slots, the family meets the count and dimension bounds for many smaller spaces. More precisely, for $t=\lfloor b^{1/8}\rfloor$,
$
 2^{2s}b^2\le b^3,\qquad b(d')^{16}\le m^{16},\qquad
 2^{2s}b^2\le t^{32},\qquad t(d')^2\le m^2 .
$

**Proof.**

The square in the leaf count permits the direct [pair_closure](12_subfields.md#6_auxiliary/12_subfields::lem::pair_closure) test. The counting argument of [tree](13_synchronization.md#6_auxiliary/13_synchronization::lem::tree) gives $b\le u(v'/u)^{8/7}\le(v')^{8/7}$, where $u$ is the number of centers. We can charge both expansions to $m$ in one calculation. Write $D=18990$, $D_0=9$ and $C=121607$. Then
$
 \begin{aligned}
 b^7(d')^{32}
 &\le v^{16}(2^{Ds+D_0}w_0)^{32}\\
 &\le 2^{(32D+48)s+32D_0+16}m^{32}
 \le b^5 m^{32}.
 \end{aligned}
$
Indeed $32D+48+32D_0+16\le5C$ and $s\ge1$. Cancel $b^5$ and take square roots. This proves the required dimension bound directly on the input allowance. It avoids assigning a separate fraction of the savings to an intermediate allowance.

Clearly $2^{2s}\le b$. For the integer parameter, $t\ge4$ and $(t+1)^2\le2t^2$, so $b<(t+1)^8\le16t^8\le t^{12}$. Also $2^{4s}\le b\le t^{16}$, whence $2^{2s}b^2\le t^8(t^{12})^2=t^{32}$. Finally $(t(d')^2)^8\le b(d')^{16}\le m^{16}$. This treatment includes every unused slot in the count. $\blacksquare$

---

## Independent rectangles

<a id="6_auxiliary/14_components::lem::individual"></a>`lem::individual` << [def::component](#6_auxiliary/14_components::def::component), [def::requests](#6_auxiliary/14_components::def::requests)

**Lemma (Individual success or a terminating table).**

One can either obtain a non-full restriction using the single or orbit family, or establish full success of all individual rectangles, with witnesses for the source generators and for identity to target.

**Proof.**

1. **A table on one orbit.** With primitive central idempotents $f_j,e_i$ put
   $$
                    V_{ji}=f_j V e_i,\qquad x_{ji}=f_j x e_i,
                     \qquad y_{ji}=f_j y e_i .
   $$
   These spaces sum directly to $V$. Conjugation permutes the idempotents genuinely because defects act by inner automorphisms. The maps $v\mapsto r_h^{-1}v p_h$ identify the moved spaces. For $z=(j,i)$ impose
   $$
                    x_{ji} a_i p_h=b_j r_h y_{j^h,i^h}
   $$
   with fresh units at its endpoints, and similarly to the source. Such units extend by identities on the other factors. Composing the physical matrices and inverting them on reversed comparisons proves ternary closure for each orbit table with its prescribed index movements.

2. **Failure.** Test identity to target and source generators to source for each member by pulling back the destination. These checks are equivalent to fullness by composition and inversion. Apply [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) on the rectangle, treating zero spaces directly. On an orbit of size $t$ each dimension is at most $m/t$. On a translate of a subgroup fixing a pair with the specified series use [rectangle](7_descent.md#6_auxiliary/7_descent::thm::rectangle) on $V_{ji}$.

   All corrections and adjusted lifts preserve the required subspace by the hypotheses, so the same proof applies. If $t=1$, the group itself has the series by concatenation. Request the single non-full restriction. Otherwise request the $t^2$ exact entries and apply [tables](2_tables.md#6_auxiliary/2_tables::lem::tables). Either failure terminates. On full success the nonzero support is invariant and agrees for $x$ and $y$. $\blacksquare$

---

<a id="6_auxiliary/14_components::lem::endpoints"></a>`lem::endpoints` << [def::component](#6_auxiliary/14_components::def::component)

**Lemma (Endpoint cosets on words).**

After full individual success consider the homogeneous algebra on a nonzero rectangle $z$,
$$
               \mathcal K_z=\{(b_j,a_i): b_j x_{ji}=x_{ji}a_i\}.
$$
On either endpoint its projection, when proper, gives the cosets of [cosets](11_batches.md#6_auxiliary/11_batches::def::cosets) on the whole rectangle orbit. The word convention applies even if the two projections are treated separately.

**Proof.**

1. **Physical pairs and vertex maps.** For a word $g$ take products $p_g,r_g$ of the given lifts. At each vertex choose semilinear implementing maps $s_{i,g}$ for conjugation on the simple factor by transporting matrix units as in [inner](7_descent.md#6_auxiliary/7_descent::lem::inner). Take products along words and inverses on reversed steps.

   Field motions are genuine on labels. A right pair with matrix $a p_g$ gives maps $a_i s_{i,g}$, and the left pair with matrix $b r_g$ gives $b_j s_{j,g}$. For fixed word these are independently arbitrary invertible maps with the required field motions before imposing the comparisons.

   These choices respect multiplication. In $a p_g a' p_h$, the intervening $a'$ is transported back by $p_g$, exactly the conjugation implemented by $s_{i,g}$. For an identity word $d$ choose $a=p_d^{-1}, b=r_d^{-1}$. The physical identities give maps centralizing all local matrices and hence scalars. At every occurrence of one vertex the scalar is the same. This argument uses no surjectivity of a projection of $\mathcal K_z$.

   For example, on a right vertex the product of two maps is

   $$
         (a_i s_{i,g})(a'_{i^g}s_{i^g,h})
          =a_i(s_{i,g} a'_{i^g} s_{i,g}^{-1})s_{i,gh}.
   $$

   The middle parenthesis is the $i$-component of $p_g a' p_g^{-1}$. This is the same coefficient that occurs on collecting $a p_g a' p_h$ into a left unit and the new product lift $p_{gh}$. In this calculation $gh$ denotes a concatenation of words.

2. **The projected algebra.** The units of $\mathcal K_z$ are exactly the homogeneous invertible comparisons at the empty word. They project onto the units of each projected algebra by [lift](2_tables.md#6_auxiliary/2_tables::lem::lift). An actual comparison conjugates the homogeneous algebras onto their counterparts, including singular elements, by substitution and inverse transport.

   For a fixed word all passes are a left unit multiple of one witness. The projected source cosets compose with equality by composing comparisons and then using the inverse of a witness. Target cosets differ by the identity target witness at the destination. Properness is transported throughout the orbit. The scalars just constructed give the simultaneous condition of [cosets](11_batches.md#6_auxiliary/11_batches::def::cosets). $\blacksquare$

---

## Paying for shared endpoints

<a id="6_auxiliary/14_components::lem::proper"></a>`lem::proper` << [def::component](#6_auxiliary/14_components::def::component)

**Lemma (A proper projection at an endpoint).**

If one endpoint projection in [endpoints](#6_auxiliary/14_components::lem::endpoints) is proper, one can obtain a terminating non-full restriction without recursion or a transitive family of simultaneous leaf cosets retaining all true center maps. For $v$ total leaves and center rank and field degree $p,\ell$ these obey
$$
                  \ell p^2\le m,\qquad
                  \ell p^2\sqrt v\le2^{Ds}m
$$
for an absolute $D$.

**Proof.**

1. **Multiplicity.** Use the chosen endpoints of the rectangle orbit as $u$ centers with $w$ incidences per center. Each corresponding nonzero $V_{ji}$ is a sum of $r\ge1$ copies of the natural row module on the right or column module on the left. Indeed the diagonal units split the module and the off-diagonal units identify those images over the center field. The multiplicity is constant on the orbit. Thus
   $$
                         u w\ell p r\le m,\qquad u\ell p^2\le m .
   $$
   The second bound uses the coefficient-algebra charge. If $r\ge p$, take $v=uw$ and use the projected cosets of [endpoints](#6_auxiliary/14_components::lem::endpoints) directly, including their common scalars on words. Then $\ell p^2v\le m$.

2. **Subspaces for $r<p$.** On a right center use the row span $Y_z$ of the component in the $r$ natural copies. Its dimension is between one and $r$. Intrinsically it consists of the rows killed by every matrix in the right annihilator of $x_{ji}$. Indeed all matrices killing the row span are in the annihilator, and a vector outside is separated by such a matrix.

   On a left center use the common kernel on rows of the $r$ columns of $x_{ji}$. Its codimension lies between one and $r$. It is the sum of the row images of the left annihilator, since every matrix with image in this kernel belongs to that annihilator.

   Form the target spaces from $y$. The component equation with invertible endpoints conjugates the corresponding annihilators onto one another by the respective physical maps. Thus the intrinsic subspaces move by the prescribed semilinear vertex maps, independently of any choice of multiplicity coordinates.

   For instance on the right let $P$ and $R$ be the physical coordinate changes with $x_{ji} P=R y_{j^h,i^h}$. A matrix $a$ kills $x_{ji}$ on the right exactly when $P^{-1}aP$ kills $y_{j^h,i^h}$ on the right, by multiplying the equation by $P^{-1}aP$. A row annihilated by all such $a$ is therefore carried to a row annihilated by all the transported matrices. On the left the same computation transports the images of all left annihilators using $R$. This proves the claimed motions without identifying the $r$ copies at the destination with those at the source.

3. **Aggregating.** Put $L=w r/p$ and $R=\lceil2^{s+1}\max(1,L)\rceil$. For $R\le w$ use [cover](11_batches.md#6_auxiliary/11_batches::lem::cover) at a center stabilizer with $k\le s^2R$ indices per center and at most $2^s w/R$ leaves at each. Otherwise use singletons, $k=w$. Take sums of the $Y_z$ on the right or intersections on the left. The resulting subspaces are nonzero proper. The dimension on the right or codimension on the left is positive and at most $2^s w r/R\le p/2$ for the cover, and at most $r<p$ for singletons.

   Compare the aggregate dimensions by a color table using [tables](2_tables.md#6_auxiliary/2_tables::lem::tables). Return if non-full. Otherwise all dimensions agree by transitivity. Comparisons of the subspaces with prescribed field motion give unit cosets of proper $K_i$-linear preserving algebras. Find witnesses by completing bases. They conjugate the whole preserving algebras. These cosets contain the required maps and their scalars, with
   $$
                 v=uk,\qquad
                 \ell p^2v\le s^2 2^{s+2}u\ell p^2\max(1,L)
                                  \le s^2 2^{s+2}m .
   $$
   To check both bounds used here, $k\le s^2 R$ even for the singleton choice, since that choice has $k=w<R$. Rounding up gives $R\le 2^{s+2}\max(1,L)$. The last inequality in the display follows from

   $$
          u\ell p^2\max(1,L)
           =\max(u\ell p^2,uw\ell p r)\le m .
   $$

   Since $v\ge1$, the same upper bound holds with $\sqrt v$ in place of $v$. $\blacksquare$

---

<a id="6_auxiliary/14_components::lem::full"></a>`lem::full` << [def::component](#6_auxiliary/14_components::def::component), [def::requests](#6_auxiliary/14_components::def::requests)

**Lemma (Full projections at both endpoints).**

If the individual comparisons are full and both algebra projections on every nonzero rectangle are full, one can resolve the comparison, return a non-full restriction using at most the single or orbit family, or supply leaf cosets with $\ell p^2\sqrt v\le m$ as in [proper](#6_auxiliary/14_components::lem::proper).

**Proof.**

Apply [paths](10_paths.md#6_auxiliary/10_paths::thm::paths). Use $m$ for the dimension charge there. The injective multiplication from a simple block into an incident nonzero rectangle in [edge](10_paths.md#6_auxiliary/10_paths::lem::edge) lands inside $V_{ji}$ since $V$ is stable under the coefficients. This suffices for the disjoint-edge bound in [pair](10_paths.md#6_auxiliary/10_paths::lem::pair). Thus a path table of size $t$ has entry and first endpoint dimensions at most $m/\sqrt t$.

Handle certification and rejection directly, and solve a non-full marked-set condition by [tables](2_tables.md#6_auxiliary/2_tables::lem::tables). For a path table test fullness as in [paths](10_paths.md#6_auxiliary/10_paths::thm::paths). On failure request a single non-full restriction when $t=1$, using the series for $H$, or the orbit entries for $t\ge2$. Return the resulting restriction.

On full success take the first endpoints as centers and the $v=t$ ordered pairs as leaves. Their projected homogeneous algebras are proper by [pair](10_paths.md#6_auxiliary/10_paths::lem::pair). Keep the maps for actual words, including the fixed target transfer. Their coset and conjugation laws hold on words. The simultaneous scalars from [endpoints](#6_auxiliary/14_components::lem::endpoints) satisfy the path identities by [shorten](10_paths.md#6_auxiliary/10_paths::lem::shorten). Therefore [cosets](11_batches.md#6_auxiliary/11_batches::def::cosets) applies. The first-endpoint condition retains every true solution even if the path repeats intermediate vertices or the two endpoints belong to the same coefficient algebra. $\blacksquare$

---

<a id="6_auxiliary/14_components::lem::return"></a>`lem::return` << [def::component](#6_auxiliary/14_components::def::component), [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Lemma (Returning to physical matrices).**

A full relaxation on the selected vertex orbit, retaining the simultaneous scalars for identity words, gives a side restriction containing all corresponding physical pairs.

**Proof.**

1. **Independence of the word.** Take the right side for notation. Retain all maps of the prescribed field types off the selected orbit. At the empty word the product kernel is $A_1^\times$ for a proper unital subalgebra $A_1<A$, using the returned algebras on the orbit and the unaltered simple blocks elsewhere. Admit the physical pair $(h,a p_g)$ for a word $g$ of permutation $h$ when the maps $a_i s_{i,g}$ from [endpoints](#6_auxiliary/14_components::lem::endpoints) lie in the retained source sets.

   Replacing $g$ by $d g$ for an identity-permutation word $d$ gives the same matrix by composing first with the physical identity over $d$. This changes the vertex maps by exactly the retained simultaneous scalars. The inverse word gives the converse. Any two words for $h$ are related this way up to cancellation. The same holds for target comparisons by the right coset property.

   Concretely let $p_d\in A^\times$ be the lift of $d$. The factorization

   $$
       (1,p_d^{-1}p_d)(h,a p_g)
        =(h,(p_d^{-1}p_d a p_d^{-1})p_{dg})
        =(h,a p_g)
   $$

   exhibits the coefficient for the new word as $a p_d^{-1}$. The first factor has physical matrix $1$ but its vertex maps can be nontrivial scalars. The simultaneous-scalar condition puts exactly these maps in the source relaxation over $d$. Thus multiplying by them preserves admission in both the source subgroup and its target right coset.

2. **Subgroup and witnesses.** Products and inverses of physical pairs agree with the operations on their vertex maps. The admitted pairs therefore form a subgroup onto $H$, since over each word all choices of semilinear maps with the required field types are independently realizable. Its matrices normalize $A_1$ by conjugation of the retained algebras.

   At the empty word the physical matrices in this subgroup have precisely the retained units on the selected orbit and arbitrary units elsewhere. This gives $A_1^\times$ even when some of the smaller algebras happen to have the same units as their ambient blocks. One strict block dimension decrease suffices for $A_1<A$.

   Recover the generator lifts by removing $s_{i,g}$ on the right and using the linear block coordinates. Target passes give the subgroup times the recovered representative over identity. True pairs survive since the corresponding vertex maps do. On the other side use $b r_g$ throughout, with the same multiplication law. $\blacksquare$

---

<a id="6_auxiliary/14_components::thm::component"></a>`thm::component` << [def::component](#6_auxiliary/14_components::def::component), [def::requests](#6_auxiliary/14_components::def::requests)

**Theorem (Two normalizing systems on an invariant subspace).**

One can return a restriction on the permutation labels or a side restriction. The recursive work belongs to at most one family of [requests](#6_auxiliary/14_components::def::requests), and occurs only on returning a non-full permutation restriction. The remaining deterministic bit cost is $2^{O(s)}N^{O(1)}$, including the explicit algebra data and returned lists.

**Proof.**

Use [individual](#6_auxiliary/14_components::lem::individual), then [proper](#6_auxiliary/14_components::lem::proper) or [full](#6_auxiliary/14_components::lem::full) as applicable. The zero support gives full success once the individual comparisons pass. Unless there is a terminating answer, these steps supply a single transitive family with $v$ leaves and
$$
                      \ell p^2\le m,\qquad
                      \ell p^2\sqrt v\le2^{Ds}m
$$
for an absolute $D$. No recursive request has occurred on this path.

Apply [sync](13_synchronization.md#6_auxiliary/13_synchronization::thm::sync) with $M=2^{Ds}m$ and threshold constant at least $16D$ as well as any desired lower bound. For the large levels each charged dimension is at most
$$
                \frac{2^{Ds}m}{b^{1/8}}\le \frac{m}{b^{1/16}} .
$$

The constant $D$ in this application is obtained from the multiplicity and covering argument before choosing the synchronization threshold. Since $\log b\ge Cs\ge16Ds$, we can spend a factor $b^{1/16}$ to absorb $2^{Ds}$ and still save $b^{1/16}$. No choice of the threshold here changes the earlier multiplicity bound.

The other alternative has degree at most $3s/4$ and charged dimension at most $2^{O(s)}\ell p^2\le2^{O(s)}m$. The full answer gives [return](#6_auxiliary/14_components::lem::return) without requests. All specified tests and the decompositions and witness recoveries are linear and algebra operations in explicit coordinates, with the bounded permutation searches of the preceding results. This proves the asserted cost. $\blacksquare$
