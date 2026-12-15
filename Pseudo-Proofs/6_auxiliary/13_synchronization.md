---
namespace: 6_auxiliary/13_synchronization
imports:
  - 11_batches.md
  - 12_subfields.md
  - 2_tables.md
  - 6_projections.md
  - 8_prescriptions.md
  - 9_centers.md
---

# Synchronizing the maps at each center

We require the same matrix at every leaf above a center. The construction first combines batches at levels with many indices. At a level with few indices we are already at the original centers. We then keep the child cosets themselves, so that the remaining comparisons use strictly fewer letters.

## A transitive tree of covers

<a id="6_auxiliary/13_synchronization::def::budget"></a>`def::budget` << [6_auxiliary/11_batches::def::cosets](11_batches.md#6_auxiliary/11_batches::def::cosets)

**Definition (Synchronization budget).**

Let $H$ be a direct product on three disjoint parts of the $s$ letters, each of size in $[s/4,s/2]$. Use the leaf cosets of [cosets](11_batches.md#6_auxiliary/11_batches::def::cosets), including the word version. Charge dimensions of spaces over extension fields by their dimension over $F$. Take a budget
$$
                              M\ge\ell p^2\sqrt{uw}.
$$
Fix a positive integer $C\ge8$ to be chosen sufficiently large, and put $R_0=2^{Cs}$ and $R_1=2^{8s}$. The constants in the construction at levels with at least $R_0$ parents will be independent of $C$.

---

<a id="6_auxiliary/13_synchronization::lem::tree"></a>`lem::tree` << [def::budget](#6_auxiliary/13_synchronization::def::budget)

**Lemma (Transitive levels of bounded size).**

After [subfields](12_subfields.md#6_auxiliary/12_subfields::thm::subfields), suppose $n$ leaves per center remain, $1\le n\le w^2$. There is an equivariant rooted forest of indexed subsets, with the $u$ centers as roots and singleton occurrences of the leaves at the bottom. Each level is transitive, each node stabilizer is transitive on its subset, and the child subsets cover their parent. Every level has size at most $(uw)^{16/7}$. Every internal level other than the roots has size at least $R_0$. A parent has at most $s^2 R_1$ children, except at roots with $u<R_0$ where $s^2R_0$ suffices.

**Proof.**

1. **Subdivision.** Use threshold $R_0$ at roots with $u<R_0$ and $R_1$ everywhere else. For a subset of size $n_0\le R$ at the current threshold, create its individual leaves, even for $n_0=1$, and stop. Otherwise use [cover](11_batches.md#6_auxiliary/11_batches::lem::cover) on the subset with the parent stabilizer. Write $k$ for the number of children and $n_1$ for their common subset size. Then
   $$
                  R\le k\le s^2R,\qquad n_1\le2^s n_0/k .
   $$
   Use the equivariant coset construction over all parents. Repeated occurrences of an underlying subset have distinct indices. Continue with the new subsets.

   The forest is on occurrences. For instance, a leaf covered by two children of one parent gives two different descendants, each with its own parent. We never choose one of these occurrences by a tie-breaking order. The action permutes the indices, and the map from occurrences to original leaves is equivariant. This both preserves transitivity and allows the two copies to be tested independently.

2. **Counting.** Each covering step reduces the size by at least $2^{7s}$. For $t$ such steps, $t\le(\log n)/(7s)$. The product of level size and subset size grows by at most $2^s$ per covering step and stays unchanged at the final subdivision. Each level therefore has size at most
   $$
                      u n\,2^{st}\le u n^{8/7}\le(uw)^{16/7}.
   $$
   For the last inequality use $n\le w^2$ and $u\ge1$. The reason for the exponent $8/7$ is that a covering step may duplicate the mass by $2^s$ but shrinks each individual set by at least $2^{7s}$. A small root either produces the final singletons or creates at least $R_0$ children. All later internal levels are at least as large. $\blacksquare$

---

<a id="6_auxiliary/13_synchronization::lem::large"></a>`lem::large` << [def::budget](#6_auxiliary/13_synchronization::def::budget)

**Lemma (Processing the large levels).**

For a sufficiently large absolute $C$, all internal levels with at least $R_0$ nodes can be processed from the bottom up. A failure gives rejection or a proper containing coset with at most $b^3$ exact two-unit requests, each of dimension at most $M/b^{1/8}$, where $b$ is the number of nodes on that failed level. Successful levels make no recursive requests and give proper $K_i$-algebras with comparison cosets on their nodes, retaining the original maps on their subsets.

**Proof.**

1. **Data at an internal node.** Use [tree](#6_auxiliary/13_synchronization::lem::tree). At each node take a separate copy of the original space at its center. Allow independent maps even at different nodes over the same center. Every common solution at the center still satisfies all necessary tests on its subsets.

   For original singleton occurrences of the ratio equations use the arrows of [ratios](12_subfields.md#6_auxiliary/12_subfields::lem::ratios). Their output dimensions sum to at most $2kp$ at a parent with $k$ children. At least one arrow has proper projected algebra, hence the parent containing it has proper projection.

   In all other cases the children carry proper $K_i$-algebras and permutation cosets from the subfield step or the previous successful level. Use [convert](11_batches.md#6_auxiliary/11_batches::lem::convert) to obtain a transitive family of arrows with total output dimension at most $kp$ at the parent and proper projection. The linear and field data are transported on the occurrence indices.

   There is one inductive invariant. For a given original solution, attach its center map to every occurrence above that center. At the singleton level this satisfies all selected requirements. When several children are combined, the copies have the very same center map, so the parent's comparison passes with that map too. Successful projection preserves it even though a subsequent use of the parent coset may allow other maps. Thus failure excludes the tested label. Passing a relaxed test alone does not certify the original constraints.

2. **Comparison and cost.** Apply [batch](11_batches.md#6_auxiliary/11_batches::lem::batch). Success supplies proper projected algebras and cosets of exactly the required type for the next level. At a root this is already the desired full relaxation. Failure ends the construction. There are at most $2^s b^2\le b^3$ exact requests. Each has charged dimension at most
   $$
                   2^{O(s)}\ell (p+2kp)^2\le2^{Ds}\ell p^2
   $$
   for an absolute $D$ independent of $C$, since $k\le s^2 R_1$. By the level bound,
   $$
                      M\ge\ell p^2 b^{7/32}.
   $$
   Indeed $b\le(uw)^{16/7}$ gives $b^{7/32}\le\sqrt{uw}$. The constant $D$ in the comparison cost can be fixed now, since every large parent uses at most $s^2 2^{8s}$ children. Choose an integer $C$ with $C\ge8$ and $3C\ge32D$. Then $b\ge2^{Cs}$ implies $2^{Ds}\le b^{3/32}$. Consequently

   $$
            2^{Ds}\ell p^2
                 \le b^{3/32}\frac{M}{b^{7/32}}
                 =\frac{M}{b^{1/8}} .
   $$

   At successful levels only specified tests and linear projections were needed. At the first failed level solve its table and stop. In particular the recursion count never includes the product of the branching factors of several large levels. $\blacksquare$

---

## Few original centers

<a id="6_auxiliary/13_synchronization::lem::pencils"></a>`lem::pencils` << [def::budget](#6_auxiliary/13_synchronization::def::budget)

**Lemma (Operator tests at a small root).**

Suppose $u<R_0$ and no recursive request has yet been made. Stop at the roots before converting the remaining $n\le s^2R_0$ children per center to arrows. If these children are ratio conditions or have semisimple proper $K_i$-algebras, there is a full relaxation or a non-full restriction. Only a non-full result can use requests, at most $2^{O(s)}$ exact two-unit tests on at most $3s/4$ letters, each of charged dimension at most $2^{O(s)}\ell p^2$.

**Proof.**

1. **Common coordinates.** It suffices to construct $K_i$-spaces $D_i$ of dimension $a\le2^{O(s)}$ transported genuinely and semilinearly with the center field motions. Give them a transported distinguished vector and two linear evaluations into $\operatorname{End}_{K_i}P(i)$ taking it to the identity, with a nonscalar source value. Require the resulting operator equations as necessary conditions.

   To apply [moving](9_centers.md#6_auxiliary/9_centers::thm::moving) choose a base center and one transport to each center. Identify the fields by their motions, the domains by these transports and the center spaces by entrywise field transport. In these coordinates the evaluations are linear over the base center field since the argument and output field changes cancel. Each movement now uses the stabilizer element of [centers](9_centers.md#6_auxiliary/9_centers::def::centers). This costs at most $2^{O(s)}u^4$ requests of charged dimension at most $\ell p^2 a$, in the stated degree. Transport the answer back to the original coordinates.

   The distinguished vector identifies the two changes of basis as inverses. A nonscalar value ensures there is a constraint on the change of basis at some center. Transitivity is used when converting full projected success into proper kernel algebras at every center.

2. **Ratio children.** For each pair occurrence $r$ of [ratios](12_subfields.md#6_auxiliary/12_subfields::lem::ratios), use one basis vector $e_r$ in addition to the distinguished one. Carry it to $e_{r^h}\beta_{r,h}$ and extend semilinearly. The composition law gives a genuine action. Use the two ratio matrices as its two evaluations. The equations are precisely the ratio constraints, and $a=n+1$.

3. **Semisimple children.** For a child $z$ form the commutant $E_z$ of $C_z$ inside the center matrices. By the decomposition in [convert](11_batches.md#6_auxiliary/11_batches::lem::convert), it is a product of full matrix algebras acting on the multiplicity spaces over the block fields. If it consisted only of the $K_i$-scalars, there would be a single block over $K_i$ with multiplicity one, contradicting properness of $C_z$.

   Conjugations $t\mapsto U_{z,h}^{-1}tU_{z,h}$ are genuine on these commutants, since the left defect is a $C_z$-unit. In a base child stabilizer take the kernel of motion on $K_i$, of index at most $2^s$ by [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian). Apply [escape](8_prescriptions.md#6_auxiliary/8_prescriptions::lem::escape) to its linear action on $E_z$ with $J$ the one-dimensional scalar algebra.

   Span the translates by stabilizer coset representatives over $K_i$. This produces a stabilizer-invariant space $T_z$ of dimension $2^{O(s)}$ containing a nonscalar. Semilinear maps transport linear spans, so the construction extends unambiguously to all children by their transitive motion.

   Use the domains and evaluations
   $$
   \begin{aligned}
       D_i&=K_i\oplus\bigoplus_{z\text{ over }i} T_z,\\
       \varepsilon_i(t)&=t,\qquad
       \varepsilon'_i(t)=V_z^{-1}tV_z\qquad(t\in T_z).
   \end{aligned}
   $$
   Send a scalar in the first summand to that scalar times the identity in both evaluations, and extend the displayed formulas by addition. The first unit vector is distinguished. The action uses field motion there and the indicated conjugations elsewhere. For an allowed target map $S_i=c U_{z,h} V_{z^h}$ and $t\in T_z$,

   $$
          S_i^{-1} t S_i
                =V_{z^h}^{-1}(U_{z,h}^{-1}t U_{z,h})V_{z^h}
   $$

   since $c\in C_z^\times$ commutes with $t$. This is precisely the required operator equation. Omitting $V$ gives the source equation. Here $a\le1+n2^{O(s)}$. $\blacksquare$

---

<a id="6_auxiliary/13_synchronization::lem::radical"></a>`lem::radical` << [def::budget](#6_auxiliary/13_synchronization::def::budget)

**Lemma (Nonzero radicals at a small root).**

The remaining case of child cosets with nonzero radical has the same outputs and bounds as [pencils](#6_auxiliary/13_synchronization::lem::pencils).

**Proof.**

1. **Subspace lists.** For each child $z$ over $i$ use
   $$
                        L_z=P(i)\operatorname{rad} C_z,\qquad
                        L'_z=L_z V_z .
   $$
   They are nonzero proper subspaces by faithfulness and nilpotence, and all prescribed maps transport them by invariance of the radical. To match a list of at most $n$ such subspaces at one center under a given label action with trivial field motion, form their direct sum in separate copies of $P(i)$. A block permutation followed by the same matrix in each copy matches the sums exactly when all individual matches hold.

   Reject unequal total dimensions and accept two zero sums. For common positive dimension $r$ use row bases of the sums with an arbitrary invertible change of row basis on the left and simultaneous right multiplication on the copies. This gives a two-unit vector test of dimension at most $\ell n^2p^2$ over $F$ after charging the field degree. The genuine block permutation commutes with both algebras. For a specified movement, pull back the target indices and the entrywise field change first. Use [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) to recover a witness without recursion.

   More explicitly the ambient row length is at most $np$ and $r\le np$. With row basis matrices $D,D'$ and block permutation $P_h$, the equation asks for $B D P_h \operatorname{diag}(S,\ldots,S)=D'$. Changing the row basis by $B$ is equivalent to equality of the row spaces. Projecting that equality to block $z^h$ gives the required individual match for $z$, and taking the direct sum proves the converse. The matrix space has dimension at most $(np)^2$ over $K_i$.

2. **Blocks for one side.** Write $H=X\times Y$ with the first part and the other two. Put
   $$
       X_i=\{x\in X:i^x=i,\ \gamma_{i,x}=1\},\qquad
       Y_i=\{y\in Y:i^y=i,\ \gamma_{i,y}=1\}.
   $$
   These groups commute and conjugate to their counterparts at the moved center. Their product has index at most $(u2^s)^2$ in $H$ by the orbit and field bounds. The $X_i$-orbits $B$ of children over $i$ form a transitive system of blocks under $H$, and $X_i$ fixes every block above $i$.

   Require simultaneous matches on each $B$ using a fresh semilinear map per block. Test the source generators and the identity to the target. By composition and inversion this decides fullness of the projected test. On failure use the table on blocks with the block movement required in each entry. Composing a match, an inverse match to the same block and a third match proves ternary closure.

3. **Exact block entries.** On a branch $xyt$ for $x\in X_i,y\in Y_i$ and fixed transversal representative $t$, pull back the target list and indices by $t$, discarding incorrect center movements. The action of $y$ on $B$ is determined by the image of one point of $B$ because $y$ commutes with the transitive action of $X_i$ there. Enumerate at most $n$ images in the required pulled-back block by $Y_i$-orbit search. For each, keep the point stabilizer coset and use one representative to align the target.

   To justify the enumeration, fix $z_0\in B$. Every $z\in B$ has the form $z_0^{x'}$ with $x'\in X_i$. For $y\in Y_i$ one has $z^y=(z_0^y)^{x'}$. Thus two elements with the same image of $z_0$ agree on the whole block. After pulling back the fixed part $t$ there is no further field change from $y$. A representative of each such coset therefore suffices to align all positions of the list for the $X_i$ call.

   The remaining linear list problem is on $X_i$. Each passing $x$ works with every $y$ of the chosen coset. Thus a branch answer is a product coset followed by $t$. Combine the answers as in [batch](11_batches.md#6_auxiliary/11_batches::lem::batch), solve by [tables](2_tables.md#6_auxiliary/2_tables::lem::tables) and stop.

4. **Successful block comparisons.** For each block use the algebra
   $$
            C_B=\{a\in\operatorname{End}_{K_i}P(i):
                              L_z a\subseteq L_z\text{ for all }z\in B\}.
   $$
   It is proper since each $L_z$ is proper nonzero. Its units are exactly the linear maps stabilizing the list. All passes are its units followed by one witness, which conjugates the entire algebra to its destination counterpart. This gives a new transitive family of proper $K_i$-algebras and comparison cosets, retaining the same center maps of all original solutions.

   If these algebras are semisimple apply [pencils](#6_auxiliary/13_synchronization::lem::pencils). Otherwise use the nonzero proper subspaces $P(i)\operatorname{rad} C_B$ and their translates by the identity target witnesses. Require a single map over each center for its list of blocks. On failure form the table on centers.

   After pulling back by $t$, the index action of $X_i$ on these blocks and its field action are trivial, so the remaining linear list problem is on $Y_i$ alone with $x$ unrestricted. Combine and solve as before. Full success returns independent comparisons at each center, with proper list-preserving kernel algebras and conjugating witnesses as above.

   The distinction between the two list tests is important. At the first test one unknown matrix is allowed for each block, and only $X_i$ needs to be searched recursively for a fixed $Y_i$-image. At the second test an unknown matrix is shared by all blocks at the center. Each $X_i$ element fixes the block indices, and the new list has one subspace per block. Only $Y_i$ acts on that list. In either order, both factors together act on all $s$ letters but the recursive call sees just one of them.

5. **Cost.** Each table has at most $(un)^2$ entries with at most $(u2^s)^2n$ list requests per entry. Both retained degrees are at most $3s/4$. Only one failed stage can make requests. The bounds $u,n\le s^2 2^{Cs}$ give the stated dimensions, counts and work. $\blacksquare$

---

<a id="6_auxiliary/13_synchronization::thm::sync"></a>`thm::sync` << [def::budget](#6_auxiliary/13_synchronization::def::budget)

**Theorem (Synchronization).**

For any prescribed absolute lower bound on $C$, choose $C$ sufficiently large. One can obtain rejection, a proper containing coset of target labels, or a full relaxation of the leaf cosets including their simultaneous scalars. Only a non-full result can require recursive comparisons. All are exact two-unit requests with genuine actions. At most one of the following costs is incurred.

- For one $2^{Cs}\le b\le(uw)^{16/7}$, at most $b^3$ requests on subgroups of $H$ in charged dimension at most $M/b^{1/8}$.
- At most $2^{O(s)}$ requests on groups of degree at most $3s/4$, each in charged dimension at most $2^{O(s)}\ell p^2$.

All work outside these requests takes $2^{O(s)}N^{O(1)}$ deterministic bit operations.

**Proof.**

Apply [subfields](12_subfields.md#6_auxiliary/12_subfields::thm::subfields). Its immediate answers suffice. Otherwise construct [tree](#6_auxiliary/13_synchronization::lem::tree) and apply [large](#6_auxiliary/13_synchronization::lem::large) until a failure, successful completion, or a small root. Only in the last case use [pencils](#6_auxiliary/13_synchronization::lem::pencils) or [radical](#6_auxiliary/13_synchronization::lem::radical). Those arguments start with the intact child cosets or the original ratio occurrences. In particular the small-root treatment never needs an algorithm for arbitrary incoming arrows.

Each stage retains the original center maps at source and target. Kernels produced after the subfield step are unit groups of $K_i$-algebras and include every center scalar. Pulling the permutation systems back to words therefore retains all prescribed simultaneous scalars. The immediate common-form answer of [common](12_subfields.md#6_auxiliary/12_subfields::lem::common) retains them directly.

The returned object in the full case is a relaxation. At each center it has a proper kernel algebra and witnesses, so it can be used to shrink a coefficient algebra while retaining every genuine witness. Passing it need not solve the original comparison. A proper restriction on permutation labels ends this use of synchronization immediately.

The number of levels and their sizes are polynomial in the original explicit data. Each successful level stores actual matrices in fresh bases over the same center fields, with extensions of relative degree at most $p$ in [convert](11_batches.md#6_auxiliary/11_batches::lem::convert). The temporary enlargements for comparisons are discarded after extracting witnesses. Thus the bound on input lengths is uniform through all levels. The previous estimates include the table solutions and give the two mutually exclusive request bounds. $\blacksquare$
