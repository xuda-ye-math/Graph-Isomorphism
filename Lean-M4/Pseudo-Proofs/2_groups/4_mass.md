---
namespace: 2_groups/4_mass
imports:
  - 2_sections.md
---

# A linear bound on strict subgroup chains

The logarithm of the order can be as large as $s\log s$ on $s$ letters. We will count strict subgroup restrictions by a smaller additive quantity. Its integral version also controls changes of simple sections.

## Two measures of mass

<a id="2_groups/4_mass::def::mass"></a>`def::mass`

**Definition (Mass and integral mass).**
For a simple group $T$ put
$$
 \tau(T)=
 \begin{cases}
   \min\{\log|A_t|,10(t-1)-3\},&T\cong A_t,\quad t\ge5,\\
   \log|T|,&\text{otherwise}.
 \end{cases}
$$
For a finite group $P$ sum these contributions over a composition series with multiplicities to define $\tau(P)$. Define $\tau_0(P)$ by summing $\lfloor\tau(T)\rfloor$ over the same factors. Both sums are zero on the trivial group. A section is a quotient of a subgroup.

The distinction between the two quantities matters. For example, $A_t$ can have logarithmic order proportional to $t\log t$ but costs at most $10(t-1)-3$. The integer version rounds each factor separately, so it remains exactly additive across a normal subgroup and its quotient.

---

<a id="2_groups/4_mass::lem::size"></a>`lem::size` << [def::mass](#2_groups/4_mass::def::mass)

**Lemma (Additivity and monotonicity).**
Both masses are additive in normal extensions. One has
$$
                 \tau_0(P)\le\tau(P)\le\log|P|.
$$
Each mass is monotone on sections and decreases by at least one at every proper subgroup. For $P\le S_b$ with $b\ge2$ we have $\tau(P)\le10(b-1)-2$. For $P\le\operatorname{Aut}(T)\wr S_r$ with $T$ nonabelian simple we have $\tau(P)\le 4r\tau(T)$.

For a sequence of restrictions on $s$ fixed letters it suffices to retain the weaker estimate $\tau_0(P)\le256s$ and the unit drop at proper subgroups. Indeed this follows from the preceding inequalities for $s\ge2$. For $s=0,1$ the permutation group is trivial. The bound counts nested strict restrictions, independently of the number of sibling cosets inspected. The recursion works with any nonnegative integer measure having this initial bound and the unit decrease. Such a measure may put a different weight on alternating factors.

**Proof.**

1. **Extension laws.** Jordan–Hölder gives well-definedness and additivity of both sums. Multiplying the factor orders gives the upper bound. Each nontrivial factor contributes at least one to the integral mass.

2. **Permutation bound before using subgroup monotonicity.** In degree one the cost is zero. For a primitive group containing $A_b$ use the definition and the possible index two when $b\ge5$. In smaller degrees use the factorial. Other primitive groups have order at most $4^b$ by the Praeger–Saxl estimate<sup>[Maroti](../references.md#references::ref::Maroti)</sup>. For an intransitive group project onto one orbit and charge the kernel on the complement. For an imprimitive transitive group charge the action on $k$ blocks of size $u$ and then project the block kernel successively onto the blocks. Use $(k-1)+k(u-1)=ku-1$.

   To see the savings explicitly, in degree $b\ge2$ an intransitive split into degrees $a$ and $b-a$ costs at most $10(a-1)+10(b-a-1)=10(b-1)-10$. For an imprimitive action both $k,u\ge2$. The induction hypothesis on the top and on all the block kernel projections gives at most

   $$
               10(k-1)-2+k(10(u-1)-2)=10(b-1)-2(k+1).
   $$

   Here the induction is on the permutation degree. No estimate for the mass of a subgroup in terms of its ambient group's mass has been used. The primitive cases in the preceding paragraph also give the required saving of two.

   If $b\ge5$ and the subgroup is proper in $A_b$, the primitive case containing $A_b$ disappears. The primitive bound $2b$ and both displayed savings now give at most $10(b-1)-4$. Its logarithmic order is also at most $\log |A_b|-1$, so the smaller of the two caps drops by at least one.

3. **Sections.** A proper subgroup of any simple group therefore has mass at least one below that simple group's mass. For every other simple type use the log order alone. Intersect a composition series with a subgroup. Each induced factor embeds in the corresponding old simple factor, and at least one is proper for a proper subgroup, by multiplying orders. Quotients use additivity. For a proper subgroup $H<T$ of a simple group, $\tau_0(H)\le\lfloor\tau(H)\rfloor\le\lfloor\tau(T)\rfloor-1$. Intersecting with the same series proves the strict decrease for $\tau_0$ as well.

4. **Products with permutations.** Fix a generating pair of $T$ by [GK](../references.md#references::ref::GK). Its two images determine an automorphism, so $|\operatorname{Aut}(T)|\le |T|^2$. This gives $\tau(\operatorname{Aut}(T))\le2\tau(T)$ whenever $\tau(T)=\log|T|$. When the alternating cap is strictly smaller, the degree is at least seven and [outer](2_sections.md#2_groups/2_sections::lem::outer) gives an outer group of order two. Its contribution is one, so the same bound holds.

   The base of the wreath product contributes at most $2r\tau(T)$ and the position action at most $10r$. Since every nonabelian simple group has order at least $60$, we have $10r\le2r\tau(T)$. Apply step 3 to the specified subgroup of the wreath product. $\blacksquare$
