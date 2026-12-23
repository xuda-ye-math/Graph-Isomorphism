---
namespace: 3_algebra/4_affine
imports:
  - ../2_groups/1_presentations.md
  - 1_fields.md
  - 2_solvable.md
---

# Affine actions and simple quotients

An affine equation can be restricted repeatedly as the answer coset shrinks. The following reductions use no hypothesis on the origin of the module. In particular we can apply them to a subgroup of a direct product even when the action is given only on that subgroup.

## Reduction to simple modules

<a id="3_algebra/4_affine::def::affine_action"></a>`def::affine_action` << [3_algebra/1_fields::def::field_data](1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Definition (Affine action and principal cocycles).**
An affine action on a finite-field space is specified on the generators by a linear representation $g\mapsto\bar g$ and an additive correction $f(g)$ satisfying

$$
                   x^g=x\bar g+f(g),\qquad
                   f(gh)=f(g)\bar h+f(h).
$$

A function satisfying this second identity is a cocycle. A principal cocycle has the form $f(g)=v\bar g-v$ for one fixed vector $v$. Such functions form a linear subspace of the space of cocycles. We call the residue modulo this subspace the class of a cocycle. Submodules and simple quotients always refer to the linear part.

---

<a id="3_algebra/4_affine::lem::simple_quotients"></a>`lem::simple_quotients` << [def::affine_action](#3_algebra/4_affine::def::affine_action)

**Lemma (Descent through simple quotients).**
One affine vector instance reduces to a sequence of simple-module cocycle equations over the prime field. The sum of their dimensions is at most the initial prime-field dimension. The group on each successive space is a subgroup of its predecessor.

**Proof.**

1. **Moving the origin.** First write the matrices and vectors in a basis over the prime field. Translate the source $x$ to zero by replacing the cocycle by $x\bar g+f(g)-x$ and subtracting $x$ from the target. Write the resulting equation as $f(g)=w$. A zero-dimensional problem is immediate. Otherwise choose an invariant subspace $W$ such that $V/W$ is simple, using [module_factors](1_fields.md#3_algebra/1_fields::prop::module_factors). Impose the equation modulo $W$. On a nonempty answer $Sh$ the image $f(S)$ lies in $W$, and

   $$
           f(sh)=w\quad\Longleftrightarrow\quad
           f(s)=(w-f(h))\bar h^{-1}\in W.
   $$

2. **Iterating the reduction.** The subgroup part $S$ stabilizes zero modulo $W$, so $f(s)\in W$ for all $s\in S$. Also $f(h)\equiv w\bmod W$ and $W$ is invariant. Hence the displayed right side belongs to $W$. Solve exactly one affine problem there on $S$, then restore $h$ on the right. At the next step recompute a simple quotient for the restricted group. Each dimension used is exactly the dimension removed, so their sum is bounded by the initial dimension. This is the invariant-subspace argument of [LM](../references.md#references::ref::LM). $\blacksquare$

---

<a id="3_algebra/4_affine::lem::translation_kernel"></a>`lem::translation_kernel` << [def::affine_action](#3_algebra/4_affine::def::affine_action)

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

2. **Corrected generators.** The corrected generators together with the kernel of $f|_J$ generate the stabilizer of zero, since they map onto $H/J$ and contain its full kernel within this stabilizer. Its right coset by $j_w$ is the answer. Use the additive calculation of [scalar_preimage](2_solvable.md#3_algebra/2_solvable::lem::scalar_preimage), which does not assume the ambient group solvable. $\blacksquare$

---

## The nonprincipal case

<a id="3_algebra/4_affine::lem::commuting_restriction"></a>`lem::commuting_restriction` << [def::affine_action](#3_algebra/4_affine::def::affine_action)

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

<a id="3_algebra/4_affine::lem::unique_minimal"></a>`lem::unique_minimal` << [def::affine_action](#3_algebra/4_affine::def::affine_action)

**Lemma (Unique minimal normal subgroup).**
If $L$ acts faithfully and simply on $V$ over $\mathbb F_p$ and admits a nonprincipal cocycle $f$, its unique minimal normal subgroup $M$ is nonabelian. The restriction $f|_M$ is nonprincipal.

**Proof.**

1. **Normal subgroups.** Each nontrivial normal subgroup $A$ has $V^A=0$ since the fixed space is invariant under $L$ and the action is faithful. The restriction to $A$ is semisimple since translates of a simple $A$-submodule span $V$. By [commuting_restriction](#3_algebra/4_affine::lem::commuting_restriction) the restriction $f|_A$ is nonprincipal. Two distinct minimal normal subgroups centralize each other, contradicting the second test of the same lemma. There is at least one since the trivial group admits only the zero cocycle.

2. **Excluding the abelian case.** An abelian minimal normal subgroup is elementary abelian. If it is a $p$-group then acting on the finite set of vectors gives a number of fixed vectors divisible by $p$. Zero is fixed, so there is a nonzero fixed vector. If its order is prime to $p$, average the affine orbit of zero to obtain a fixed point $t$. Then $f(a)=t-t\bar a$ on the subgroup, again impossible. $\blacksquare$

---

<a id="3_algebra/4_affine::lem::listed_image"></a>`lem::listed_image` << [def::affine_action](#3_algebra/4_affine::def::affine_action), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (Nonprincipal image in a product).**
Let $H\le S\times\prod_{j=1}^k D_j$ with $S$ solvable. Suppose an affine action of $H$ descends through its linear image $L$ on a simple prime-field module and the descended cocycle is nonprincipal. Then the whole affine action factors through one projection to $D_j$. If the coordinate groups $D_j$ are listed, the transporter can be found by a scan of one such group and polynomial work in the explicit data.

**Proof.**

1. **One coordinate suffices.** Denote the map onto $L$ by $\pi$. By [unique_minimal](#3_algebra/4_affine::lem::unique_minimal) every nontrivial normal subgroup of $L$ contains the same nonabelian minimal normal subgroup $M$. This $M$ is perfect since its commutator subgroup is characteristic and nontrivial. Let $K_i$ be the kernels in $H$ of the individual coordinate projections, including the solvable coordinate. If no $K_i$ were killed by $\pi$, each $\pi(K_i)$ would contain $M$. The same would hold for any intersection of such kernels, since
   $$
           \pi(K_i\cap K_j)\ \supseteq\
             [\pi(K_i),\pi(K_j)]\ \supseteq\ [M,M]=M .
   $$
   Induction contradicts $\bigcap_i K_i=1$. A factorization through a solvable projection is impossible, since $M\le L$. In particular this case never arises for $k=0$.

2. **Computing the answer.** Compute the projection kernels and test their generators in the given linear action by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). Choose $j$ with $K_j\le\ker\pi$. Enumerate only the actual image of $H$ at $j$ with lifts, test the affine equation and pull the successful coset back to $H$ with the full kernel. The lifts give well-defined affine maps by descent. For a nonempty set of successful lifts, their differences from a fixed one, together with the kernel, generate the subgroup part. This is local work and ends in one compressed answer. $\blacksquare$
