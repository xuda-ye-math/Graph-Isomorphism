---
namespace: 9_structure/2_links
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/5_compact.md
  - ../4_tables/4_match.md
  - ../8_restriction/1_tables.md
  - 1_factors.md
---

# Extending a conjugation map from one root

Suppose the cross comparisons for both the image of $A$ modulo $S$ and the individual tables $U$ in $G$ are full. The coordinates can still obstruct one another. We follow the root extension argument of [ADS](../references.md#references::ref::ADS). The classical computation below makes all tests for a component in the group at one vertex, even when the component has many vertices.

## From stabilizers to isomorphisms

<a id="9_structure/2_links::def::links"></a>`def::links` << [9_structure/1_factors::def::layer](1_factors.md#9_structure/1_factors::def::layer), [9_structure/1_factors::def::individual](1_factors.md#9_structure/1_factors::def::individual), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Definition (Row links).**
Under the two fullness assumptions above put
$$
 K_i^u=K\cap A^{uu}_{ii},\qquad J_i^u=S\cap K_i^u .
$$
Write $p_D:S\to D$ for extraction of a coordinate. For list $u$ form a graph on $\mathcal D$. Include the directed edge $e=(i,D,E)$ for $D\ne E$ if the projection of $J_i^u$ on $D\times E$ is the graph of an isomorphism $\theta_e^u:D\to E$. Include the reverse edge with inverse label. Edges in different rows remain distinct. Write $e^g=(i^g,D^g,E^g)$. The maps $g_D$ of [layer](1_factors.md#9_structure/1_factors::def::layer) and all edge labels act on the right.

---

<a id="9_structure/2_links::lem::diagonal"></a>`lem::diagonal` << [def::links](#9_structure/2_links::def::links), [9_structure/1_factors::def::layer](1_factors.md#9_structure/1_factors::def::layer)

**Lemma (The row stabilizers are determined by links).**
For every $u,i$ the subgroup $J_i^u$ projects onto each $D$. Each projection on distinct $D,E$ is either full or the graph of one of the links. Explicitly,
$$
 J_i^u=\{s\in S:p_E(s)=p_D(s)^{\theta_e^u}
                        \text{ for every link }e=(i,D,E)\}.
$$
In particular $N_S(J_i^u)=J_i^u$. The graphs and labels can be computed from the tables.

**Proof.**

1. **Surjective projections.** Both fullness assumptions hold in every direction by [symbols](../8_restriction/1_tables.md#8_restriction/1_tables::lem::symbols). Apply the first to the image of any $k\in K$ and the second to $k$ at $D$. Since $K$ fixes the rows and $D$, we obtain
   $$
                K_i^u S=K,\qquad K_i^u C_D=K.
   $$
   Indeed the adjustments in $S$ and $C_D$ are in $K$ and hence the adjusted arrows are in $K_i^u$. The second equality makes $K_i^u$ surject onto $Q_D$. Its normal subgroup $J_i^u$ has image inside $\operatorname{Inn}(D)$, since the other coordinates of $S$ centralize $D$. A trivial image would give a surjection from $K_i^u/J_i^u\simeq K/S$ onto $Q_D$, excluded by [maximal](1_factors.md#9_structure/1_factors::lem::maximal). The nontrivial image is all of $\operatorname{Inn}(D)$ by minimality. This is exactly full projection to $D$.

2. **Matching simple factors.** Apply [diagonals](../2_groups/2_sections.md#2_groups/2_sections::lem::diagonals) to the projection onto all the individual simple factors of $S$. No diagonal class contains two simple factors of one $D$, by part 1. Between the simple factors of $D$ and $E$, common classes therefore give a partial matching. It is invariant under $K_i^u$ since this group normalizes $J_i^u$ and preserves each of $D,E$.

   Its images on both sets of factors are transitive by $K_i^u C_D=K$ and the same identity for $E$. A nonempty matching must therefore cover both sets. It gives an isomorphism on the whole of $D$ to the whole of $E$. An empty matching gives the full product. All pairwise links specify exactly the diagonal classes and the identifications within them.

3. **Normalizer and computation.** Normalizing the graph of $\theta:D\to E$ by $(a,b)\in D\times E$ implies
   $$
       (a^\theta)^{-1} t^\theta a^\theta=b^{-1}t^\theta b
                 \qquad(t\in D).
   $$
   Thus $b=a^\theta$ since $Z(E)=1$. A normalizer in $S$ must satisfy every link and lies in $J_i^u$, including when some factors have no links. Compute $J_i^u$ as a kernel, then use [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) on the direct product to project to pairs. The order of each projection distinguishes the two cases. For a graph, lift generators of $D$ within that projection and read their images in $E$. These are isomorphisms on identified simple factors as in [joint](1_factors.md#9_structure/1_factors::lem::joint). $\blacksquare$

---

<a id="9_structure/2_links::lem::criterion"></a>`lem::criterion` << [def::links](#9_structure/2_links::def::links), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Lemma (Link criterion).**
Every $g\in G$ sends the underlying graph for $u$ to the graph for $v$ by $e\mapsto e^g$, ignoring the isomorphism labels. It belongs to $\mathcal T^{uv}(A)$ precisely when
$$
                     \theta_e^u g_E=g_D\theta_{e^g}^v
                      \qquad(e=(i,D,E)).
$$

**Proof.**

For each $i$, choose $s^{(i)}\in S$ such that $s^{(i)}g$ passes this row by [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Every such arrow conjugates $J_i^u$ onto $J_{i^g}^v$ by the arrow laws and normality of $S$. Its actions on the row and the vertices are those of $g$. Thus the unlabelled edge sets correspond in both directions. In particular they coincide for $g=1$.

Conjugating a graph of an isomorphism carries its pairs to $(t^{g_D},(t^{\theta_e^u})^{g_E})$. By [diagonal](#9_structure/2_links::lem::diagonal) the displayed identities are exactly $(J_i^u)^g=J_{i^g}^v$ for every row. A match satisfies them. Conversely compare this equality with the one for $s^{(i)}g$. It gives $s^{(i)}\in N_S(J_i^u)=J_i^u$. Removing this source stabilizer leaves $g$ itself passing row $i$. $\blacksquare$

---

## Testing a proposed root map

<a id="9_structure/2_links::def::roots"></a>`def::roots` << [def::links](#9_structure/2_links::def::links)

**Definition (Root tables).**
In the common graph let $D_0,D_1\in\mathcal D$ and let $\mathcal C$ be the connected component of $D_0$. Put $g\in V^{uv}_{D_0D_1}$ when $D_0^g=D_1$ and there exist isomorphisms $\phi_D:D\to D^g$ for $D\in\mathcal C$ satisfying
$$
       \phi_{D_0}=g_{D_0},\qquad
       \theta_e^u\phi_E=\phi_D\theta_{e^g}^v
              \quad(e=(i,D,E)\text{ in }\mathcal C).
$$
Only the map at the root is prescribed by conjugation. A path from the root forces each further map, so the family, if it exists, is unique. The input to this test consists of the block permutation of $g$ and the root map $g_{D_0}$.

---

<a id="9_structure/2_links::lem::root_tables"></a>`lem::root_tables` << [def::roots](#9_structure/2_links::def::roots), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [2_groups/5_compact::def::compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Classical computation of a root entry).**
The sets $V^{uv}_{D_0D_1}$ are four transporter tables. For each entry at most $|\mathcal D|+1$ applications of the compatible table algorithm suffice, on subgroups of the joint image of $G_{D_0}/C_{D_0}$ in $P_0\times B_{D_0}$. The row counts are polynomial in $d,|I|,1+\log|K|$.

**Proof.**

1. **Arrows and parameters.** For successive solutions $g,h$ with families $\phi,\psi$, the family at $gh$ is $\phi_D\psi_{D^g}$. Inversion uses the inverse family, and identities give identity families. Thus the arrow laws and coset property hold. First choose $t$ carrying $D_0$ to $D_1$ or certify failure. Candidates lie in $G_{D_0}t$. Multiplying on the left by $C_{D_0}$ changes neither the block permutation nor the root map. We can therefore store the subgroup of parameters modulo $C_{D_0}$ as in [joint](1_factors.md#9_structure/1_factors::lem::joint), with one representative $t$ on the original cover.

2. **One additional distance.** Adjoin a formal loop at each vertex with identity label, carried to the loop at the image vertex. Let $\mathcal C_j$ be the ball of radius $j$ around $D_0$. Initially only the root map is assigned. In round $j$, for each edge $e:D\to E$ starting in $\mathcal C_j$, the proposed value at $E$ is
   $$
                (\theta_e^u)^{-1}\phi_D\theta_{e^g}^v.
   $$
   Require all proposals at the same vertex to agree. Loops force agreement with previous assignments. The resulting family on $\mathcal C_{j+1}$ obeys all equations starting in $\mathcal C_j$. Run the round even when the ball already fills the component, to check all remaining edges.

3. **A string on ordered pairs.** Represent each vertex $D=T^r$ by the disjoint union $Y_D$ of $r$ copies of $Y(T)$, using the common identifications of [joint](1_factors.md#9_structure/1_factors::lem::joint). Write the same symbols for the induced bijections. Form tokens $(e,a)$ with tail $D\in\mathcal C_j$ and $a\in Y_D$. Use as positions **all ordered pairs** of tokens whose edges end at the same vertex. Give the pair $((e,a),(f,b))$ the source color
   $$
                     \mathbf 1\{a^{\theta_e^u}=b^{\theta_f^u}\}.
   $$
   Use the corresponding target graph, ball and labels for $v$. A candidate with its old assignments maps each token to $(e^g,a^{\phi_D})$. It induces a bijection of position sets.

   Preservation of color one equates the two proposed values on each point of the common terminal domain, since both edge maps are bijections onto that domain. Conversely equal proposals preserve both colors by injectivity. Equality of these induced maps is equality of the isomorphisms by faithfulness. This is where a domain polynomial in $d$ is essential.

4. **The group acting in a round.** Maintain the successful partial parameters as $Jt$, where $t$ now denotes one surviving representative and $J$ the corresponding source subgroup, stored modulo $C_{D_0}$. At radius zero the group is $G_{D_0}$ and the root map is conjugation. At every later radius the partial equations are closed under composition and inversion, by the same calculation as in part 1 since distances from the appropriate roots are preserved. Consequently the partial assignments for $J$ give a genuine action on the old tokens by uniqueness. In particular the assignment for $h t$ is that for $h$ followed by that for $t$.

   Compute these maps on generators and on $t$ along paths in the ball. Pull the target colors back along the bijection for $t$. Apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) to the resulting string problem on $J/C_{D_0}$. If successful, lift the new generators, include $C_{D_0}$, and multiply the returned representative by $t$ on the right. Retain this one new coset. All assignments on the enlarged ball are again forced by the root. This proves the invariant inductively. The final coset is the required entry.

5. **Size.** There are at most $|I||\mathcal D|^2+|\mathcal D|$ edges including loops. Each carries at most $3rd\log d$ tokens, with $r\le\log|K|$, and the number of positions is at most the square of the number of tokens. There are at most $|\mathcal D|+1$ rounds. These positions are local to a round. The row set of the resulting root tables is still just $\mathcal D$. $\blacksquare$

---

## Realizing the maps by group elements

<a id="9_structure/2_links::lem::propagation"></a>`lem::propagation` << [def::roots](#9_structure/2_links::def::roots), [def::links](#9_structure/2_links::def::links), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Lemma (From one root to a whole component).**
Fix $g$ and a direction $uv$. Suppose an element $s g$ of $Sg$ belongs to the root entry for $D_0,D_0^g$. Retain $p_{D_0}(s)$ only. There is a unique choice of correction coordinates on this component, with that root coordinate, satisfying all its link equations. Choices on different components are independent.

**Proof.**

Use the single-row corrections $s^{(i)}g$ from [criterion](#9_structure/2_links::lem::criterion). Write $p_D(n)$ for the desired correction on $D$, starting with $p_{D_0}(n)=p_{D_0}(s)$. Along $e=(i,D,E)$ set
$$
             p_E(n)=(p_D(n)p_D(s^{(i)})^{-1})^{\theta_e^u}\,p_E(s^{(i)}).
$$
To see the order of the factors, compare the equation for $n g$ with that for $s^{(i)}g$ on this edge. The latter already carries the graph of $\theta_e^u$ onto the required graph. The two equations hold together exactly when $n(s^{(i)})^{-1}$ normalizes the source graph on these two coordinates. By the normalizer calculation in [diagonal](#9_structure/2_links::lem::diagonal) this says
$$
          p_E(n)p_E(s^{(i)})^{-1}=(p_D(n)p_D(s^{(i)})^{-1})^{\theta_e^u}.
$$

Start with the abstract extension in [roots](#9_structure/2_links::def::roots) for $s g$. Induct along a spanning tree. If conjugation by $n g$ agrees with its map at $D$, the formula realizes the forced map at $E$. An element of $E$ realizing that map is unique since $Z(E)=1$. Thus the assignment gives the abstract family on the entire component. The other edges hold as well, since the family already satisfies them. This also proves independence of path and of the selected single-row lifts. On an isolated vertex only the root coordinate is used.

Coordinates on other components act trivially by conjugation here and do not affect the top permutation. Hence the construction can be carried out independently on every component. $\blacksquare$

---

<a id="9_structure/2_links::prop::nonabelian"></a>`prop::nonabelian` << [9_structure/1_factors::def::layer](1_factors.md#9_structure/1_factors::def::layer), [9_structure/1_factors::def::individual](1_factors.md#9_structure/1_factors::def::individual), [def::roots](#9_structure/2_links::def::roots), [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Proposition (One nonabelian step).**
In the radical-free case of [layer](1_factors.md#9_structure/1_factors::def::layer), a restriction is obtained with at most one descent to the proper quotient $G/S$. The only tables sent down have rows $I$ or $\mathcal D$. All local table calls use the joint images of [joint](1_factors.md#9_structure/1_factors::lem::joint) or their subgroups.

**Proof.**

1. **Earlier exits.** If projecting $A$ leaves a failure, return by [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Otherwise construct $U$ by [individual_tables](1_factors.md#9_structure/1_factors::lem::individual_tables). On a failure in $U$ return by [individual_repair](1_factors.md#9_structure/1_factors::lem::individual_repair). These exits do not continue to the link calculation. On the remaining branch both assumptions of [links](#9_structure/2_links::def::links) hold.

2. **Root comparison.** Construct $V$ by [root_tables](#9_structure/2_links::lem::root_tables). Each solution of $A$ belongs to every required root entry by [criterion](#9_structure/2_links::lem::criterion), taking the actual conjugations as the extension. If the image tables of $V$ modulo $S$ have a cross failure, descend once on them and return the lifted restriction. Otherwise, in each prescribed $Sg$ and for one root per component, lift the coset in that root entry by [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Use [propagation](#9_structure/2_links::lem::propagation) on each component. By [criterion](#9_structure/2_links::lem::criterion) the assembled element is a cross match of $A$.

3. **Kernel generators.** For direction $xx$ and $g=1$, project $V^{xx}_{D_0D_0}\cap S$ onto the chosen root of each component. The intersection is the kernel of the quotient map on a subgroup. Extend its projected generators by [propagation](#9_structure/2_links::lem::propagation) with identity row corrections and put identity coordinates on the other components.

   Indeed a homogeneous solution satisfies $p_E(n)=p_D(n)^{\theta_e^x}$, so propagation is a homomorphism on the allowed root subgroup. Every homogeneous match has one of these root projections on each component and is determined by them. Conversely each propagated generator is a match. This generates exactly $S\cap\mathcal T^{xx}(A)$. Apply [fibers](../8_restriction/1_tables.md#8_restriction/1_tables::lem::fibers) to obtain the full cross answer, which gives the required restriction. $\blacksquare$
