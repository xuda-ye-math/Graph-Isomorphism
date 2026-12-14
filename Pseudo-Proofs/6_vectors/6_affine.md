---
namespace: 6_vectors/6_affine
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/3_services.md
  - ../2_algebra/1_fields.md
  - ../2_algebra/2_solvable.md
  - ../3_tables/2_wreath.md
  - ../5_auxiliary/18_algorithm.md
  - 1_slots.md
  - 3_coordinates.md
  - 4_sources.md
  - 5_entries.md
---

# Affine equations and the relative vector algorithm

For a simple quotient, first remove translations. A principal cocycle then gives the linear problem already treated. Otherwise the cocycle is detected on individual simple factors, whose action on one component can be solved internally.

## Reduction to simple modules

<a id="6_vectors/6_affine::def::affine_action"></a>`def::affine_action` << [6_vectors/1_slots::def::transport_data](1_slots.md#6_vectors/1_slots::def::transport_data)

**Definition (Affine action and principal cocycles).**
An affine action on a finite-field space is specified on the generators by a linear representation $g\mapsto\bar g$ and an additive correction $f(g)$ satisfying

$$
                   x^g=x\bar g+f(g),\qquad
                   f(gh)=f(g)\bar h+f(h).
$$

A function satisfying this second identity is a cocycle. A principal cocycle has the form $f(g)=v\bar g-v$ for one fixed vector $v$. Such functions form a linear subspace of the space of cocycles. We call the residue modulo this subspace the class of a cocycle. Submodules and simple quotients always refer to the linear part.

---

<a id="6_vectors/6_affine::lem::simple_quotients"></a>`lem::simple_quotients` << [def::affine_action](#6_vectors/6_affine::def::affine_action)

**Lemma (Descent through simple quotients).**
One affine vector instance reduces to a sequence of simple-module cocycle equations over the prime field. The sum of their dimensions is at most the initial prime-field dimension. The group on each successive space is a subgroup of its predecessor.

**Proof.**

1. **Moving the origin.** Translate the source $x$ to zero by replacing the cocycle by $x\bar g+f(g)-x$ and subtracting $x$ from the target. Write the resulting equation as $f(g)=w$. A zero-dimensional problem is immediate. Otherwise choose an invariant subspace $W$ such that $V/W$ is simple, using [module_factors](../2_algebra/1_fields.md#2_algebra/1_fields::prop::module_factors). Impose the equation modulo $W$. On a nonempty answer $Sh$ the image $f(S)$ lies in $W$, and

   $$
           f(sh)=w\quad\Longleftrightarrow\quad
           f(s)=(w-f(h))\bar h^{-1}\in W.
   $$

2. **Iterating the reduction.** The subgroup part $S$ stabilizes zero modulo $W$, so $f(s)\in W$ for all $s\in S$. Also $f(h)\equiv w\bmod W$ and $W$ is invariant. Hence the displayed right side belongs to $W$. Solve exactly one affine problem there on $S$, then restore $h$ on the right. At the next step recompute a simple quotient for the restricted group. Each dimension used is exactly the dimension removed, so their sum is bounded by the initial dimension. This is the invariant-subspace argument of [LM](../references.md#references::ref::LM). $\blacksquare$

---

<a id="6_vectors/6_affine::lem::translation_kernel"></a>`lem::translation_kernel` << [def::affine_action](#6_vectors/6_affine::def::affine_action)

**Lemma (Removing translations).**
Suppose $V$ is simple over $\mathbb F_p$ for the linear action of $H$ and $J$ is any given normal subgroup of $H$ acting linearly as the identity. Either $f(J)=0$ and the affine action descends to $H/J$, or $f(J)=V$ and one can solve $f(g)=w$ by additive corrections alone.

**Proof.**

1. **Translation image.** The restriction to $J$ is additive and $f(g^{-1}jg)=f(j)\bar g$ for $j\in J$. The image is a subspace over the prime field and is invariant under $H$. Simplicity gives the two cases. In the second case take $j_w\in J$ with $f(j_w)=w$. For each generator $g$ of $H$, find $j_g\in J$ with $f(j_g)=-f(g)$. Then $f(gj_g)=0$.

   Indeed $f(g^{-1})=-f(g)\bar g^{-1}$ by evaluating at $g g^{-1}$. Substitution gives

   $$
      f(g^{-1}j g)
        =-f(g)\bar g^{-1}\bar j\bar g + f(j)\bar g + f(g)
        =f(j)\bar g ,
   $$

   since $\bar j=1$. Also $f(j_1 j_2)=f(j_1)+f(j_2)$, so the image of $J$ is closed under all prime-field multiples. This explains the initial restriction to the prime field.

2. **Corrected generators.** The corrected generators together with the kernel of $f|_J$ generate the stabilizer of zero, since they map onto $H/J$ and contain its full kernel within this stabilizer. Its right coset by $j_w$ is the answer. Use the additive calculation of [scalar_preimage](../2_algebra/2_solvable.md#2_algebra/2_solvable::lem::scalar_preimage), which does not assume the ambient group solvable. $\blacksquare$

---

## The nonprincipal case

<a id="6_vectors/6_affine::lem::commuting_restriction"></a>`lem::commuting_restriction` << [def::affine_action](#6_vectors/6_affine::def::affine_action)

**Lemma (Two tests for a principal restriction).**
Let $f$ be a cocycle on a group $L$ acting on $V$, and let $V^A$ denote the fixed space of a subgroup $A$.

1. If $A$ is normal in $L$, $V^A=0$ and $f|_A$ is principal, then $f$ is principal.
2. If $B$ centralizes $A$ and $V|_B$ is semisimple with $V^B=0$, then $f|_A$ is principal.

**Proof.**

1. **Normal restriction.** Subtract the principal cocycle agreeing with $f$ on $A$. For the difference $h$, the equality $ga=(gag^{-1})g$ gives $h(g)\bar a=h(g)$ for every $a\in A$. Thus $h$ vanishes.

2. **Commuting subgroups.** Acting on values makes the space of all maps $A\to V$ a direct sum of copies of $V|_B$. The cocycles on $A$ and their principal subspace are invariant under $B$ because the actions commute. Every subquotient of this map space is semisimple without trivial constituents. Yet for $a\in A$ and $b\in B$,

   $$
         f(a)\bar b-f(a)= f(b)\bar a-f(b)
   $$

   by comparing $ab$ and $ba$. For a fixed $b$ the right side is precisely the principal cocycle with defining vector $f(b)$. Modulo the principal subspace the class of $f|_A$ is therefore fixed by every $b\in B$. The space of maps is a finite direct sum of copies of $V|_B$, one for each $a\in A$. Semisimplicity makes each subquotient a sum of the same possible simple types, none trivial. Its fixed space is zero. Thus this class vanishes. $\blacksquare$

---

<a id="6_vectors/6_affine::lem::unique_minimal"></a>`lem::unique_minimal` << [def::affine_action](#6_vectors/6_affine::def::affine_action)

**Lemma (Unique minimal normal subgroup).**
If $L$ acts faithfully and simply on $V$ over $\mathbb F_p$ and admits a nonprincipal cocycle $f$, its unique minimal normal subgroup $M$ is nonabelian. The restriction $f|_M$ is nonprincipal.

**Proof.**

1. **Normal subgroups.** Each nontrivial normal subgroup $A$ has $V^A=0$ since the fixed space is invariant under $L$ and the action is faithful. The restriction to $A$ is semisimple since translates of a simple $A$-submodule span $V$. By [commuting_restriction](#6_vectors/6_affine::lem::commuting_restriction) the restriction $f|_A$ is nonprincipal. Two distinct minimal normal subgroups centralize each other, contradicting the second test of the same lemma. There is at least one since the trivial group admits only the zero cocycle.

2. **Excluding the abelian case.** An abelian minimal normal subgroup is elementary abelian. If it is a $p$-group then acting on the finite set of vectors gives a number of fixed vectors divisible by $p$. Zero is fixed, so there is a nonzero fixed vector. If its order is prime to $p$, average the affine orbit of zero to obtain a fixed point $t$. Then $f(a)=t-t\bar a$ on the subgroup, again impossible. $\blacksquare$

---

<a id="6_vectors/6_affine::lem::local_affine"></a>`lem::local_affine` << [def::affine_action](#6_vectors/6_affine::def::affine_action), [6_vectors/1_slots::def::transport_data](1_slots.md#6_vectors/1_slots::def::transport_data)

**Lemma (Small affine component images).**
Suppose $L$ is a section of $G$ satisfying the hypotheses of [unique_minimal](#6_vectors/6_affine::lem::unique_minimal). Write $M=T_1\times\cdots\times T_r$ for the decomposition into nonabelian simple factors. There is a computable decomposition $V=\bigoplus_{j=1}^r V_j$, with factors permuted transitively by the linear action of $L$. On each $V_j$ the affine image of the stabilizer $L_j$ of $T_j$, using the $j$-component of $f$, has order at most $2^{2\eta}$. The module $V_j$ is simple for $L_j$, and the affine action factors through its conjugation image on $T_j$.

**Proof.**

1. **Cohomology.** We give the direct-product cohomology argument needed here, related to [GKKL](../references.md#references::ref::GKKL). The restriction of $V$ to $M$ is semisimple by the translate argument. The support of a simple constituent is the set $J$ of indices acting nontrivially on it. Group the isotypic components by support into spaces $V_J$. The group $L$ is transitive on the supports that occur, since each orbit sum is an $L$-submodule. No support is empty, since $V^M=0$. For each $j\in J$ the fixed space of $T_j$ on $V_J$ is zero by normality of $T_j$ in $M$ and simplicity of the constituents.

   Suppose $|J|\ge 2$. Take $A=T_j$ for $j\in J$ and $B$ the product of all other factors. Both groups have zero fixed space on $V_J$. Restriction to $B$ is semisimple by the translate argument on each simple $M$-constituent. Apply both parts of [commuting_restriction](#6_vectors/6_affine::lem::commuting_restriction) in $M$ to the $V_J$-component of $f|_M$. It is principal. Transitivity would give this conclusion for every support, contradicting [unique_minimal](#6_vectors/6_affine::lem::unique_minimal).

   In this application $T_j$ is normal in $M$. First the commuting test shows principality on $T_j$ because the complementary product $B$ has no fixed vectors and acts semisimply. Next the normal-subgroup test promotes principality to $M$ because $T_j$ has no fixed vectors. Each support has the same size by transitivity. If this size were at least two, adding the defining vectors in the direct sum over supports would give a principal cocycle on all of $M$.

2. **Singleton supports.** Thus all supports are singletons. They all occur by faithfulness. Write $V_j=V_{\{j\}}$. This space is the span of $v\bar t-v$ for $v\in V$ and $t$ in any generating list of $T_j$. Indeed these differences span the differences for all products by telescoping, and on each constituent supported on $j$ the difference space for $T_j$ is a nonzero $M$-submodule. Use [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) to find the factors, their generators and their stabilizers. A nonzero proper $L_j$-submodule in $V_j$ would give a nonzero proper $L$-submodule by summing its translates in the distinct summands. Hence $V_j$ is simple for $L_j$.

   For the spanning claim put $D_j=\sum_{t} V(\bar t-1)$, with $t$ in the generating list. The identity $v(\overline{ab}-1)=(v\bar a)(\bar b-1)+v(\bar a-1)$ treats products, and $v(\bar a^{-1}-1)=-(v\bar a^{-1})(\bar a-1)$ treats inverses. Thus $D_j$ contains the differences for every element of $T_j$. On all other singleton supports these differences vanish. On a simple summand supported at $j$ they span a nonzero invariant subspace and hence the whole summand. This gives the announced computation by row reduction.

3. **Component cocycles.** Denote the component cocycle on $L_j$ by $f_j$. Its restriction to $T_j$ is nonprincipal. Otherwise the formula

   $$
          f(g^{-1}t g)=f(t)\bar g+f(g)-f(g)\overline{g^{-1}t g}
   $$

   shows by conjugacy that all the corresponding restrictions are principal. The other factors act trivially on $V_j$ and are perfect, so their component cocycles, which are additive homomorphisms there, vanish. Combining the principal restrictions would make $f|_M$ principal.

   More explicitly, if $g$ sends $j$ to $k$ and $f_j(t)=v\bar t-v$ on $T_j$, projection of the conjugacy formula to $V_k$ gives the principal cocycle there with defining vector $v\bar g-f(g)_k$. Thus one principal component would force each corresponding component to be principal. For a product of the commuting simple factors, the cocycle identity then gives the principal cocycle defined by the sum of these vectors.

4. **Centralizers.** Set $C=C_{L_j}(T_j)$. This subgroup is normal in $L_j$. If it acts nontrivially on $V_j$, its fixed space is zero and its restriction semisimple by simplicity for $L_j$. The second test of [commuting_restriction](#6_vectors/6_affine::lem::commuting_restriction) contradicts the preceding paragraph. Thus it acts trivially. Commutativity now gives $f_j(C)\subseteq V_j^{T_j}=0$. The affine image factors through a subgroup of $\operatorname{Aut}(T_j)$, of order at most $|T_j|^2\le 2^{2\eta}$ by two-generation<sup>[GK](../references.md#references::ref::GK)</sup>. $\blacksquare$

---

## Work and requests

<a id="6_vectors/6_affine::thm::vector"></a>`thm::vector` << [1_groups/3_services::def::wreath](../1_groups/3_services.md#1_groups/3_services::def::wreath), [def::affine_action](#6_vectors/6_affine::def::affine_action), [6_vectors/4_sources::def::source](4_sources.md#6_vectors/4_sources::def::source), [6_vectors/4_sources::def::weight](4_sources.md#6_vectors/4_sources::def::weight)

**Theorem (Relative affine vector transport).**
For any section of $G\in\widehat\Gamma_d$, affine vector transport takes at most $P^{O(1)}N^{O(1)}$ short requests over $G$, each of encoded bit length at most $P^{O(1)}N^{O(1)}$. Outside these requests the work is
$$
                      2^{O(\Omega)} F_d^{O(1)}N^{O(1)},
$$
where $\Omega$ is the maximum weight in [leaf](5_entries.md#6_vectors/5_entries::prop::leaf) over all linear leaves, or zero if none occur. If the linear part comes from [source](4_sources.md#6_vectors/4_sources::def::source) on $a$ points, then $\Omega=O(\log(a+2)+\log N)$. For prime-field dimension at most $(d+2+\log N)^{O(1)}$ the work is $F_d^{O(1)}N^{O(1)}$ even without such a source.

**Proof.**

1. **Simple quotients.** Restrict scalars to the prime field. Use [simple_quotients](#6_vectors/6_affine::lem::simple_quotients) and translate the source to zero. In each current simple quotient compute the linear kernel by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). Apply [translation_kernel](#6_vectors/6_affine::lem::translation_kernel). If the problem remains, its action factors through the faithful linear image $L$, given as a permutation quotient on the current cover. Solve linear equations on generators to test whether $f(g)=v\bar g-v$ for a common $v$.

2. **Nonprincipal cases.** Apply [unique_minimal](#6_vectors/6_affine::lem::unique_minimal) and [local_affine](#6_vectors/6_affine::lem::local_affine). For $i^g=j$ the transition $V_i\to V_j$ sends $x_i$ to $x_i\bar g+f(g)_j$. These maps compose by the cocycle identity, since only the $i$-component contributes linearly to the $j$-component. For each ordered pair use a label transporter to move the target back by the inverse affine transition.

   On $V_i$ the stabilizer acts through a subgroup of $\operatorname{Aut}(T_i)$ containing the inner automorphisms. For $T_i=A_j$, $j\ge7$, use its natural action on $j$ letters for the entire image. Homogenize the affine action with a last coordinate one. Matching the resulting lines is exact because the last coordinate is fixed. Apply [ordinary](../5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::cor::ordinary) on this image. Its price $2^{O(j)}N^{O(1)}$ is at most $F_d^{O(1)}N^{O(1)}$ since $j\le d$. In every other case list the automorphism image by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) and select the successful elements directly.

   In row coordinates the homogenized action of $g\in L_i$ is

   $$
             (x_i,1)
              \begin{pmatrix}\bar g|_{V_i}&0\\ f_i(g)&1\end{pmatrix}
             =(x_i\bar g+f_i(g),1).
   $$

   Matrix multiplication gives exactly the cocycle law. Proportional outputs with last coordinate one have proportionality factor one. The kernel of conjugation on $T_i$ acts as the identity on the whole augmented space by [local_affine](#6_vectors/6_affine::lem::local_affine), so the matrices descend to the explicit automorphism image. Compute them on generators by lifting those generators once.

   Pull each answer back to the component stabilizer, then restore the label transporter. This gives a compatible table by the transition law. Apply [tables](../3_tables/2_wreath.md#3_tables/2_wreath::thm::tables) in the section of $G$. Passing between the section and its further quotients uses [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps).

3. **Principal cases.** For an equation $f(g)=w$ transport $v$ to $v+w$ under the linear action. Pass to the endomorphism field as in [chief_algebras](1_slots.md#6_vectors/1_slots::def::chief_algebras). Use [chief_split](1_slots.md#6_vectors/1_slots::lem::chief_split) until homogeneous and then [leaf](5_entries.md#6_vectors/5_entries::prop::leaf). Each split and each leaf uses a single table on a section of $G$.

4. **Requests.** The simple quotient dimensions sum to at most the original prime-field dimension even as the acting subgroup changes. There are polynomially many nodes by [split_cost](1_slots.md#6_vectors/1_slots::cor::split_cost). The field degree times dimension never increases during splitting. Each outside table has polynomial input size in $N$ because the entries are compressed on the original cover. Apply [tables](../3_tables/2_wreath.md#3_tables/2_wreath::thm::tables) to each. All other steps of the leaf and component algorithms are internal. This proves both request bounds and the stated estimate in terms of $\Omega$.

   There is no branching over the possible passes of a simple quotient. Its table returns the full coset. The remaining equation uses its subgroup and one translated target as in [simple_quotients](#6_vectors/6_affine::lem::simple_quotients). Thus the number of table solvers is summed over the simple quotients and their splitting trees. Internal subspace calls are already included in the local work of those solvers' input constructions.

5. **Source cost.** Suppose the linear part has the stated source. All leaf operations before the fourth power preserve that description. A lift to an earlier subgroup, a restriction to a stabilizer, a simple quotient or summand and a scalar extension are allowed in [source](4_sources.md#6_vectors/4_sources::def::source). Passing from a simple prime-field module to its endomorphism field preserves the underlying prime-field module, as required in [two](4_sources.md#6_vectors/4_sources::lem::two). A principal cocycle changes only the two vectors.

   Apply [cost](4_sources.md#6_vectors/4_sources::thm::cost) before taking fourth powers. A local group at a small slot is an image of a subgroup of the corresponding automorphism group by [formal](3_coordinates.md#6_vectors/3_coordinates::lem::formal). Rounding its log order as in [weight](4_sources.md#6_vectors/4_sources::def::weight) changes the weight by at most a constant factor. Hence these positions contribute $O(\log(a+2))$. The retained letters contribute $O(\log m)$ by [reduce](3_coordinates.md#6_vectors/3_coordinates::prop::reduce), with $m\le N^{O(1)}$. This gives the source bound.

   For example, for a local position coming from $T_v$ we have $a_v\le1+\log|\operatorname{Aut}(T_v)|$, so $h(a_v)\le1+\log(1+\log|\operatorname{Aut}(T_v)|)$. Sum the bound with [cost](4_sources.md#6_vectors/4_sources::thm::cost). At a retained letter the width is one and hence its contribution is exactly one. These two contributions are accounted for separately because one original slot can yield many individual letters.

   In the small dimension alternative each mixed group in [reduce](3_coordinates.md#6_vectors/3_coordinates::prop::reduce) has $D=O(r+\log(1+\log N))$ and log order at most $D\log(D+2)+O(Dr^2)$. This is $O(d+\log N)$ by [absorb](../1_groups/1_presentations.md#1_groups/1_presentations::lem::absorb). Even full enumeration suffices. The case $\log m>d^5$ already takes polynomial work outside the table. $\blacksquare$
