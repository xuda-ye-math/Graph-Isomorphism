---
namespace: 5_positions/3_batches
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/2_solvable.md
  - ../4_tables/1_labels.md
  - 1_support.md
  - 2_lifts.md
---

# Projective transport by compatible batch tables

For each batch we allow extra algebra units on a cyclic span. The extra units let a single recursive answer serve a whole coset of batch maps. The support estimate then lets us recover exact transport.

## Actions and splits of the positions

<a id="5_positions/3_batches::def::projective"></a>`def::projective`

**Definition (Projective action and linearization).**
A projective action on a vector space $X$ over a finite field $F$ is a homomorphism to $\operatorname{PGL}(X)$. Generator matrices are chosen lifts to $\operatorname{GL}(X)$. A projective module is absolutely simple if these matrices act irreducibly after extension to an algebraic closure. A linearization over an extension field is a genuine linear representation there giving the same projective maps. Invariance of a line is independent of scalar choices.

---

<a id="5_positions/3_batches::def::mixed"></a>`def::mixed` << [def::projective](#5_positions/3_batches::def::projective), [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots)

**Definition (Mixed transport).**
Partition $D$ positions into letter sets $\Omega_i$ of size at least five and sets $\Lambda_j$ of local positions of identical type. Put
$$
   \widehat G=\prod_i\operatorname{Alt}(\Omega_i)
         \times\prod_j(L_j\wr\operatorname{Sym}(\Lambda_j)),
          \qquad H\le\widehat G .
$$
The $L_j$ are listed or specified on their regular domains. Give $H$ by generators on the disjoint union of these domains and the letters, as in [slots](1_support.md#5_positions/1_support::def::slots). Write $\ell_v=\log|L_j|$ on $\Lambda_j$ and $\ell_v=0$ at a letter. We call the permutation action on all $D$ positions, forgetting the local maps, the position image.

Let $V$ be an explicit space over a finite field $F$ of characteristic $p$. We have generator matrices of a projective action of $\widehat G$ on $V$. Use $\rho(h)$ for any lift, with $\rho(1)=1$. Require that lifts of local wreath elements supported on disjoint sets of positions commute as matrices. This includes two elements of the same wreath factor as well as elements of different factors. Let $C\le\operatorname{End}_F(V)$ be a unital subalgebra commuting with every lift. The problem for $x,y\in V$ asks for the entire coset
$$
               \{h\in H:(xC)\rho(h)=yC\}.
$$
The cyclic subspace $xC$ consists of the vectors $xb$ with $b\in C$. By [units](2_lifts.md#5_positions/2_lifts::lem::units), the condition is equivalent to $x\rho(h)b=y$ for some $b\in C^\times$. Scalar changes of lift are absorbed by these units. Zero vectors are handled directly.

---

<a id="5_positions/3_batches::def::batch"></a>`def::batch` << [def::mixed](#5_positions/3_batches::def::mixed), [5_positions/2_lifts::def::tests](2_lifts.md#5_positions/2_lifts::def::tests)

**Definition (Batches and complements).**
Fix an integer $t\ge1$. Choose a family of orbits of nonempty subsets $B$ of the positions, called batches, covering every nonempty subset of at most $t$ positions by containment. Define the following subgroups of $\widehat G$.

- $M_B$ uses all alternating groups on $\Omega_i\cap B$ and all wreath factors on $\Lambda_j\cap B$. It acts trivially outside $B$.
- $\widehat Y_B$ uses all wreath factors on $\Lambda_j\setminus B$ and the alternating groups on $\Omega_i\setminus B$ of size at least five. It fixes $B$ trivially. The smaller complementary letter sets are fixed pointwise and discarded in the recursive problem.
- $H_B^\circ=H\cap(M_B\times\widehat Y_B)$ and $Y_B$ is its projection to $\widehat Y_B$. Write $H_B$ for the setwise stabilizer of $B$ in $H$.

The full cyclic span at the source is
$$
           U_B=\operatorname{span}_F\{x\rho(v):v\in\widehat Y_B\}.
$$
Use a prime for the corresponding objects obtained from the target vector $y$.

There are three groups here. The ambient group $\widehat Y_B$ determines the span and all commutation relations. The projected group $Y_B$ supplies the variables in the smaller transport problem. The subgroup $H_B^\circ$ records which pairs of a batch map and a complementary map can occur together. We will temporarily allow every pair in $M_B\times Y_B$, but restore the constraint $H_B^\circ$ before accepting an entry.

---

<a id="5_positions/3_batches::lem::products"></a>`lem::products` << [def::batch](#5_positions/3_batches::def::batch)

**Lemma (Commutation and actual projections).**
The lifts of $M_B$ and $\widehat Y_B$ commute with one another. The subgroup $H_B^\circ$ is normal in $H_B$ of index at most $48^{|B|}$. The position image of $Y_B$ is a section of the position image of $H$. One can construct the projective action of the full $\widehat Y_B$ on $U_B$ by linear algebra and permutation operations.

**Proof.**

1. **Scalar commutators.** For commuting elements their scalar commutator in a projective action is independent of lifts. Fixing either element makes it multiplicative on any subgroup centralizing that element. It is therefore trivial on a perfect such subgroup. Within a split letter set, the remaining group is either trivial or perfect. For different whole factors one can use the original perfect alternating group even when its batch restriction is small. For disjoint local positions use the commutation hypothesis.

2. **Cutting the batch.** At each letter set cut by the batch impose the sign on the batch side and the entire complementary permutation if fewer than five letters remain. The other sign is then forced by evenness on the whole set. The kernel of these homomorphisms on $H_B$ is $H_B^\circ$. No discarded set comes from an uncut factor. The number of cut factors is at most $|B|$, and each contributes at most $2\cdot4!=48$ possibilities. A transversal is found by a generator orbit in this image.

3. **Projecting the action.** On $H_B^\circ$ take the restriction of the position permutation to the retained complement. Its image is exactly the position image of $Y_B$. Compute $U_B$ by closing a span under the generators of the full $\widehat Y_B$. Scalar ambiguity does not affect this operation. Use three-cycles for letters, single-position generators and transpositions within each local type. Changes of generators use ordinary permutation membership programs by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). Restrict those matrices to $U_B$. This retains the action of all the independent maps a subsequent recursion can introduce. $\blacksquare$

---

## A compatible relaxation

<a id="5_positions/3_batches::def::entry"></a>`def::entry` << [def::batch](#5_positions/3_batches::def::batch), [5_positions/2_lifts::def::lifts](2_lifts.md#5_positions/2_lifts::def::lifts), [5_positions/2_lifts::def::tests](2_lifts.md#5_positions/2_lifts::def::tests)

**Definition (Lift algebras and relaxed entries).**
For $U=U_B$ put
$$
 \begin{aligned}
  P_B&=\{g\in M_B:U\rho(g)c_g=U\text{ for some }c_g\in C^\times\},\\
  A_B&=\{c|_U:c\in C,\ Uc\subseteq U\},\\
  s(g)&=(\rho(g)c_g)|_U \quad (g\in P_B),\qquad s(1)=1.
 \end{aligned}
$$
Use all nonempty $I\subseteq B$ of size at most $t$. For each such $I$ use all the groups $L=L(I,U_0,J)$ in [tests](2_lifts.md#5_positions/2_lifts::def::tests) inside $P_B$ with $s=|B|$. The additional watched positions impose only pointwise fixation. Define
$$
         D_L=\sum_{g\in L}s(g)A_B,\qquad D_{*,B}=\bigcap_L D_L .
$$
An entry from $B$ to $B'$ in the same orbit consists of $h\in H$ with $B^h=B'$ and
$$
        U_B\rho(h)c=U'_{B'},\qquad
        y=x f\rho(h)c,\qquad
        c\in C^\times,\quad f\in D_{*,B}^\times .
$$
The extra factor $f$ acts only on $U_B$.

For computation, form the subalgebra of $C$ preserving $U_B$ by composing $U_B\to V$ with the unknown $c\in C$ and the quotient map $V\to V/U_B$. Requiring this composite to vanish is linear in the coordinates of $c$. Restrict a basis of the solution space to $U_B$ and take its span to get $A_B$. No choice of complement for extending an endomorphism of $U_B$ is required.

---

<a id="5_positions/3_batches::lem::compatible"></a>`lem::compatible` << [def::entry](#5_positions/3_batches::def::entry), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Intrinsic relaxation).**
The $s(g)$ satisfy the lift rules modulo $A_B^\times$. All $D_L$ are unital algebras commuting with $\widehat Y_B$ on $U_B$. The entries form a compatible table and contain all exact transports in their prescribed entries. For any perfect $K\le P_B$ supported on at most $t$ positions,
$$
              s(K)\subseteq D_{*,B}^\times
                   \quad\Longrightarrow\quad
              s(K)\subseteq A_B^\times .
$$

**Proof.**

1. **Induced algebra.** The subalgebra of $C$ preserving $U_B$ maps onto $A_B$. Its units are precisely the units of $C$ preserving $U_B$, by invertibility and Cayley–Hamilton. They map onto $A_B^\times$ by [units](2_lifts.md#5_positions/2_lifts::lem::units). Products and inverses of allowed lifts give allowed lifts with a scalar absorbed into $C^\times$, so $P_B$ is a group. All choices for $g$ give exactly $s(g)A_B^\times=A_B^\times s(g)$. In fact conjugation by the lift transports the preserving algebra to itself, since $\rho(g)$ commutes with $C$ and $c_g$ normalizes $C$. This proves the lift rules in [lifts](2_lifts.md#5_positions/2_lifts::def::lifts).

   Commutation follows from [products](#5_positions/3_batches::lem::products) and the defining hypothesis on $C$. The lift rules make each $D_L$ an algebra. If $K$ has nonempty support $I$, the test family includes every test required by [separate](2_lifts.md#5_positions/2_lifts::thm::separate) for that $I$, with $|B|$ positions. This proves the implication. A group of empty support is trivial.

2. **Composition of allowed maps.** For an allowed map $\rho(h)c$ of spans, conjugation transports the source $A_B$ to the target algebra, as it normalizes $C$. The group $h^{-1}M_Bh$ equals $M_{B'}$. The transported lifts are therefore exactly target lifts up to the allowed units. Fixing positions trivially is preserved under relabeling, so all test algebras and their intersection are transported. Changing the witness for the span condition inserts a unit of $A_B$ on the source, already allowed in $D_{*,B}$.

   In detail, denote a corrected map of spans by $a=\rho(h)c$. An allowed vector map has the form $fa$, with $f$ a unit of the source intersection algebra. If $f'b$ is a second such map starting at the intermediate span, their product is

   $$
                    (fa)(f'b)=f(af'a^{-1})(ab).
   $$

   Here $af'a^{-1}$ lies in the first source algebra by the preceding transport observation. The map $ab$ again has the required form because $C$ commutes with the lifts and absorbs their scalar errors. The same calculation with $a^{-1}$ gives an allowed inverse when the two sides are exchanged. Composing forward, backward and forward gives ternary closure and the coset assertion by [solution_coset](../2_groups/1_presentations.md#2_groups/1_presentations::lem::solution_coset).

   If $y=x\rho(h)c$ holds exactly and $B^h=B'$, conjugation by $h$ sends $\widehat Y_B$ to $\widehat Y_{B'}$. Therefore the images of the spanning vectors of $U_B$ span $U'_{B'}$. This proves the span condition and we can take $f=1$ for the extra unit. $\blacksquare$

---

## Computing and correcting the entries

<a id="5_positions/3_batches::lem::entry_coset"></a>`lem::entry_coset` << [def::entry](#5_positions/3_batches::def::entry), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (One recursive call for a test coset).**
For a fixed batch pair and a fixed branch $H_B^\circ h_0$ in the transporter of the batches, all relaxed candidates in that branch can be computed by one mixed transport call per test $L$ and coset $rL$ of $L$ in $P_B$, plus enumeration of $M_B$, linear operations, unit tests and permutation intersections. The recursive group is $Y_B$ with ambient group $\widehat Y_B$. The space dimension does not increase.

**Proof.**

1. **Alignment.** Replace the target by $y'=y\rho(h_0)^{-1}$. Its span is the original target span transported by the same inverse. Temporarily use $M_B\times Y_B$ independently. Enumerate $M_B$ and find $g_0,c_0$ with $c_0\in C^\times$ and

   $$
                     U_B\rho(g_0)c_0=U'_{B}
   $$

   where on this line the prime refers to $y'$. For each fixed $g_0$ this is [unit_test](2_lifts.md#5_positions/2_lifts::lem::unit_test) with a one-dimensional extra factor. Failure gives an empty branch, since $Y_B$ preserves $U_B$ and commutes with the lifts of the batch and with $C$.

   Put $y''=y'(\rho(g_0)c_0)^{-1}\in U_B$. By [compatible](#5_positions/3_batches::lem::compatible) the possibilities in the independent product are now $g g_0 v h_0$, with $g\in P_B$, $v\in Y_B$, satisfying

   $$
                 y''=x s(g)\rho(v) f,\qquad f\in D_{*,B}^\times .
   $$

   Indeed the chosen alignment can be removed on the right. The first condition then requires $g\in P_B$, and the source extra unit can be moved to the right across $s(g)$ and $\rho(v)$. This is legitimate since $s(g)$ permutes the test algebras by conjugation and $\rho(v)$ commutes with them. Compute all the lifts by the same unit test and the algebra bases by linear equations.

2. **Individual tests.** For $g\in rL$ one has

   $$
                        s(g)D_L^\times=s(r)D_L^\times
   $$

   because lifts from $L$ are units of $D_L$ and $A_B^\times\subseteq D_L^\times$. No normality of $L$ is required. If the enumeration produces representatives for the cosets $Lr$, invert these representatives to obtain the required cosets. Make one recursive call on $U_B$ with algebra $D_L$, vectors $xs(r),y''$, actual group $Y_B$ and the restricted action of $\widehat Y_B$. The ambient matrices are supplied by [products](#5_positions/3_batches::lem::products). Their disjoint-support condition persists on restriction. The cyclic subspace formulation gives exactly the admissible $v$ for the displayed equation with $D_L$ in place of $D_{*,B}$.

   In particular $g=r l$ with $l\in L$ may change the witness in $D_L^\times$ but does not change the set of successful $v$. For each test store that entire coset of $v$ under the index $rL$. When scanning a particular $g$ we can look up its entry by testing $r^{-1}g\in L$. The scan produces no further recursive calls.

3. **Recombination.** Enumerate $g\in P_B$ and intersect, over the tests, the saved cosets for $gL$. For a fixed surviving $v$ the maps $f_L$ in the equations for the separate tests must agree. They agree on $xs(g)\rho(v)$, a cyclic generator under $\widehat Y_B$ on $U_B$. Indeed the span generated by $x\rho(v)$ equals that generated by $x$, and $s(g)$ commutes with all the lifts of $\widehat Y_B$ and is invertible. The $f_L$ commute with these lifts as well, so they agree everywhere. Their common inverse belongs to every $D_L$ by Cayley–Hamilton. This proves the condition with $D_{*,B}^\times$.

   Let $V_g\subseteq Y_B$ be the remaining coset after these intersections. For this $g$ return the set

   $$
                   \bigl((gg_0 V_g)\cap H_B^\circ\bigr)h_0 .
   $$

   We removed the common right factor $h_0$ before intersecting. The intersection takes place in $M_B\times Y_B$. A pair with arbitrary complementary coordinate from $V_g$ need not lie in $H$ before this test. The test restores exactly the pairs that lift to the original branch.

   The union over $g$ and branches is the entire entry. It is a coset when nonempty by [compatible](#5_positions/3_batches::lem::compatible), so [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) combines the answers. The only recursive space has dimension $\dim U_B\le\dim V$. $\blacksquare$

---

<a id="5_positions/3_batches::prop::exact"></a>`prop::exact` << [5_positions/1_support::def::width_cost](1_support.md#5_positions/1_support::def::width_cost),  [def::entry](#5_positions/3_batches::def::entry), [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots)

**Proposition (Restoring exactness).**
For $D\ge1$ take integer $t\ge\max(1,\log D)$ and use $\Lambda_t$ from [width_cost](1_support.md#5_positions/1_support::def::width_cost). Given the relaxed table entries, the exact solution coset can be found with at most $2^{245\Lambda_t}$ solvable subspace transports. The number of intersection requests is $2^{O(D)}$ times a polynomial in the explicit data. Additional work costs $2^{O(\Lambda_t)}$ times a polynomial in the input and table lengths, including the characteristic by value. Intersections are in $H$. The solvable transports use genuine linear representations even if the original action was projective.

**Proof.**

1. **Relaxed answer.** Solve the table by [subsets](../4_tables/1_labels.md#4_tables/1_labels::lem::subsets), since the batches form an invariant family of subsets of the $D$ positions. Emptiness rules out exact solutions by [compatible](#5_positions/3_batches::lem::compatible). Write a nonempty answer as $Sz$. Every element of $S$ satisfies the source-to-source conditions on all batches, by composing two candidates around an inverse.

2. **Perfect subgroups.** Take a perfect $K\le S$ of nonempty support $I$ of size at most $t$. Choose a batch containing $I$. Its elements are trivial off $B$, so $K\le M_B$. The source conditions give $K\le P_B$, and for every $u\in K$,

   $$
                      x=x s(u)f,\qquad f\in D_{*,B}^\times .
   $$

   The two operators commute with the full $\widehat Y_B$. Thus $s(u)f$ fixes $x\rho(v)$ for every $v\in\widehat Y_B$, and these vectors span $U_B$. Hence $s(u)=f^{-1}\in D_{*,B}^\times$. Applying [compatible](#5_positions/3_batches::lem::compatible) to the entire perfect subgroup gives $s(K)\subseteq A_B^\times$.

   Lift $s(u)^{-1}$ to a unit $b$ of $C$ preserving $U_B$. Then $x\rho(u)c_u b=xs(u)s(u)^{-1}=x$, so $u$ stabilizes $xC$. This holds for every perfect subgroup used to generate $K_t(S)$, proving that $K_t(S)$ itself stabilizes $xC$.

3. **Solvable subgroup.** Construct $N=K_t(S)$ by [slots](1_support.md#5_positions/1_support::def::slots) and take $J_0\le S$ from [selection](1_support.md#5_positions/1_support::lem::selection). Then [weighted](1_support.md#5_positions/1_support::cor::weighted) gives

   $$
                [S:NJ_0]\le\beta(S/N)\le 2^{245\Lambda_t}.
   $$

   Enumerate right cosets $NJ_0r$ by a generator search, testing equality by membership in the group generated by the lists for $N$ and $J_0$.

4. **Exact subspace test.** For a subspace $Z\le V$ use the space of endomorphisms with image in $Z$. It determines $Z$ by summing their images. Under $Z\mapsto Z\rho(g)$ this space transforms by $A\mapsto\rho(g)^{-1}A\rho(g)$, a genuine linear action independent of scalar choices.

   Apply [solvable_cost](../3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) to this action in dimension $(\dim V)^2$ on $J_0$. By [selection](1_support.md#5_positions/1_support::lem::selection) the permutation subgroup $J_0$ itself is solvable, so the class parameter of the subspace algorithm is the fixed value two.

   For the branch $NJ_0rz$, move the target $yC$ back by $(rz)^{-1}$ and compare the two encoded spaces. If $J_0$ returns $Dw$, restore the branch as $NDwrz$. Indeed an initial factor of $N$ fixes $xC$, and $ND$ is a subgroup since $N\trianglelefteq S$. Combine the successful cosets. Every exact solution is in $Sz$ and hence in a tested branch, and the final tests impose the exact condition in each branch.

   The intersection requests in the subset table precede the enumeration of solvable cosets. The construction of $K_t(S)$ examines at most $2^D$ subsets. Selection is polynomial on the regular domains. All remaining operations are polynomial in the listed records, apart from solving the tables and enumerating the indicated cosets. The endomorphism encoding is used only in the final solvable tests. $\blacksquare$
