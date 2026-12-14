---
namespace: 7_height/1_prices
imports:
  - ../1_groups/3_services.md
  - ../1_groups/4_mass.md
  - ../6_vectors/4_sources.md
---

# Prices of simple groups and the height filtration

A height witness will remove an abelian group and several products of simple groups in one layer. We use the additive mass<sup>[mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass)</sup> and assign each simple group a price. In the height argument $\omega(T)$ is this price, distinct from the weight of a set of positions in mixed transport.

## The price of a simple group

<a id="7_height/1_prices::def::price"></a>`def::price` << [1_groups/4_mass::def::mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass), [6_vectors/4_sources::def::minimum](../6_vectors/4_sources.md#6_vectors/4_sources::def::minimum)

**Definition (Two classes of prices).**
Use the fixed constants
$$
 \begin{gathered}
 c_0=16,\qquad c_{\rm out}=4,\qquad c'=2^{11},\qquad c=2^{20},\qquad C_{\rm alt}=2^{44},\\
 \lambda=1-2^{-10},\qquad \lambda_2=1-2^{-20}.
 \end{gathered}
$$
For nonabelian simple $T$ write $\mu(T)$ for its least proper subgroup index, the same quantity as $\nu(T)$ in [minimum](../6_vectors/4_sources.md#6_vectors/4_sources::def::minimum). When $T$ is nonalternating put
$$
 \begin{aligned}
 \theta(T)&=\min\{(m-1/2)\log q:T\hookrightarrow \operatorname{PGL}_m(q),\ q\text{ a prime power}\},\\
 \omega(T)&=\min\{\tau_0(T),\lceil c\theta(T)\rceil+\lceil c'\sqrt{\log|T|}\rceil\}.
 \end{aligned}
$$
The minimum exists by permutation matrices and finiteness below any specified cost. For $T=A_t$ with $t\ge5$ put
$$
             B(t)=C_{\rm alt}(\log t-1/2),\qquad
             \omega(A_t)=\min\{\tau_0(A_t),\lfloor B(t)\rfloor\}.
$$
For a nonalternating $T$, use type I when $\omega(T)=\tau_0(T)$. For $T=A_t$ use type I exactly when $\tau_0(A_t)+3\le\lfloor B(t)\rfloor$. Use type II in every remaining case. Thus type I always has price $\tau_0(T)$. Each price is a positive integer.

The type records which action a height witness must control. The alternating rule leaves two possible integer units of slack at the change of regimes. For example, if $\lfloor B(t)\rfloor=\tau_0(A_t)+1$, the price still equals $\tau_0(A_t)$ but the group already has type II. This distinction matters when passing to the alternating group on a proper subset.

---

<a id="7_height/1_prices::lem::crossing"></a>`lem::crossing` << [def::price](#7_height/1_prices::def::price)

**Lemma (Alternating price gap).**
The alternating price is nondecreasing. If $A_t$ has type II then
$$
           t>2^{41},\qquad \lfloor B(t)\rfloor-2\le\omega(A_t)\le\lfloor B(t)\rfloor .
$$
For such a type II degree $t$ and every $\lambda t<s\le t$ one has $\tau(A_s)=10s-13$. For the same $t$, if $5\le s<t$ and either $A_s$ has type I or $s\le\lambda_2t$, then
$$
                        \omega(A_s)+3\le\omega(A_t).
$$

**Proof.**

1. **Size.** Both terms in the minimum are nondecreasing. In type II we have
   $$
       10(t-1)\ge\tau_0(A_t)+3>\lfloor B(t)\rfloor\ge 3C_{\rm alt}/2 .
   $$
   This gives the claimed bound on $t$ and the price interval. If $s>\lambda t$ then $s>2^{40}$. The largest $\lfloor s/2\rfloor$ terms in $s!$ are at least $s/2$, giving $\log(s!/2)>10s$.

   In detail, $10(t-1)>3\cdot 2^{43}$ gives $t>2^{41}$. In type II the integral inequality $\tau_0(A_t)+3>\lfloor B(t)\rfloor$ implies $\tau_0(A_t)\ge\lfloor B(t)\rfloor-2$. Taking the minimum with $\lfloor B(t)\rfloor$ preserves this lower bound. For $s>2^{40}$ one has

   $$
               \log(s!/2)\ge \lfloor s/2\rfloor(\log s-1)-1>10s ,
   $$

   so the linear cap supplies $\tau(A_s)$.

2. **Gap.** We need to bound $\omega(A_s)+3$ by **both** terms of the minimum defining $\omega(A_t)$. First, the cap in $\tau(A_t)$ grows by ten from degree $t-1$ and the log order grows by $\log t>3$. Hence $\omega(A_s)+3\le\tau_0(A_s)+3\le\tau_0(A_t)$.

   Second, when $A_s$ has type I its definition gives $\omega(A_s)+3\le\lfloor B(s)\rfloor\le\lfloor B(t)\rfloor$. If instead $s\le\lambda_2t$, then

   $$
       B(t)-B(s)\ge C_{\rm alt}\log(1/\lambda_2)
         \ge 2^{44} 2^{-20}>3,
   $$

   using $-\log(1-x)\ge x$ for $0<x<1$. Thus $\omega(A_s)+3\le\lfloor B(t)\rfloor$ in this case as well. The two bounds prove the gap. $\blacksquare$

---

<a id="7_height/1_prices::lem::nonalternating"></a>`lem::nonalternating` << [def::price](#7_height/1_prices::def::price)

**Lemma (Nonalternating estimates).**
For a nonalternating nonabelian simple group $T$ one has
$$
             \log |T|\le512\log^2\mu(T),\qquad
             \omega(T)\le2^{25}\log\mu(T).
$$

**Proof.**

A minimum-index action is faithful by simplicity and primitive by maximality. As in [letters](../1_groups/3_services.md#1_groups/3_services::lem::letters), the first bound follows from [Maroti](../references.md#references::ref::Maroti). Indeed the exceptional orders are at most $24!$, the general order bound is $\mu(T)^{1+\log\mu(T)}$, and a nontrivial normal direct product of alternating groups is impossible. In a product action with solvable base, the simple group embeds in $S_r$ with $2^r\le\mu(T)$. These bounds give the displayed constant even with $\log\mu(T)$.

1. **Classical groups.** We give the coarse lower bound on $\mu$ directly, to avoid relying on a list of exact minimum indices. In the classical families use the natural projective representation of dimension $b$ with parameter $q$. The field has size at most $q^2$. Use $\operatorname{PSp}_2(q)\cong\operatorname{PSU}_2(q)\cong\operatorname{PSL}_2(q)$ in dimension two. Use the low-dimensional isomorphisms in [BT](../references.md#references::ref::BT) to treat orthogonal groups in dimensions below seven by the other families, and odd-dimensional orthogonal groups in even characteristic by the symplectic family. We show $\mu(T)\ge q^{b/8}$.

   Suppose an action restricts to a group induced by $\operatorname{SL}_h(Q)$ in which the subgroup

   $$
                  U=\left\{\begin{pmatrix}1&v\\0&I_{h-1}\end{pmatrix}:
                                    v\in\mathbb F_Q^{h-1}\right\}
   $$

   acts nontrivially. The complex permutation module contains a nontrivial character of $U$. For $h\ge3$ the subgroup $\operatorname{SL}_{h-1}(Q)$ acts transitively on the nonzero characters. Indeed the trace pairing identifies the character group with the dual vector space, and a nonzero vector can be extended to a basis of any prescribed determinant. Thus all $Q^{h-1}-1$ such characters occur. The trivial character occurs as well, giving degree at least $Q^{h-1}$.

   For the character count, the restriction of a complex permutation module to the abelian group $U$ is a sum of one-dimensional characters. A nonidentity permutation has a nonidentity permutation matrix, so nontrivial action of $U$ forces some nontrivial character. Conjugating an eigenvector by a normalizing element carries it to the eigenspace of the corresponding conjugate character. These spaces are independent, and the all-ones vector supplies a further trivial character.

   For $h=2$, the diagonal torus acts on $U$ by squares. A nontrivial character has at least $(Q-1)/2$ images, so the degree is at least $1+(Q-1)/2\ge\sqrt Q$. Apply these facts to the faithful action of degree $\mu(T)$. In each application the map from the special linear group into the projective classical group is injective on $U$, since the displayed block action of a nonidentity element of $U$ is nonscalar.

   - **Linear groups.** For a projective special linear group take $h=b$ and $Q=q$.
   - **Symplectic and orthogonal groups.** For a symplectic group take $h=b/2$ hyperbolic pairs over $\mathbb F_q$. For a remaining orthogonal group use a maximal collection of $h\ge(b-2)/2$ such pairs, so $h\ge3$. Use $A$ and $(A^{-1})^\top$ on the two isotropic halves and the identity elsewhere. The maps preserve the forms, and in the orthogonal case the subgroup lies in the derived group since $\operatorname{SL}_h(q)$ is perfect.
   - **Unitary groups.** For a unitary group of dimension $b\ge4$ use $h=\lfloor b/2\rfloor$ over $Q=q^2$ and the inverse conjugate transpose on the opposite half. The determinant is one. In dimension three use $\operatorname{SL}_2(q)$ on a nondegenerate plane with Hermitian matrix $\left(\begin{smallmatrix}0&z\\-z&0\end{smallmatrix}\right)$ for nonzero $z$ with $z^q=-z$, and the identity on the remaining line.

   For $h\ge3$ the lower exponent in base $q$ is at least $h-1$. This is at least $b/8$ in the stated applications, using $h=b$, $h=b/2$, $h\ge(b-2)/2$ or $h=\lfloor b/2\rfloor$ respectively. When $h=2$ we obtain $\sqrt Q$. This is enough for a linear group of dimension two, a symplectic group of dimension four, the indicated unitary plane in dimension three, and the unitary actions with $b=4,5$ where $Q=q^2$.

   The natural action uses a field of size at most $q^2$. Therefore $\theta(T)\le 2b\log q\le16\log\mu(T)$. The order estimate gives $\sqrt{\log|T|}\le\sqrt{512}\log\mu(T)<23\log\mu(T)$. Including both ceilings costs at most two more, and $16c+23c'+2<2^{25}$.

2. **Other types.** We use only two inequalities from the exceptional family formulas in Table 1b of [Grizzard](../references.md#references::ref::Grizzard). With the table's field parameter $q$ these are $|T|\le q^{512}$ and $\mu(T)\ge q$, outside the isolated cases below. To see the first, bound an order factor $q^e-1$ by $q^e$, a factor $q^e+1$ by $2q^e$ and $q^8+q^4+1$ by $3q^8$. Ignore any divisor in the order formula. For the untwisted families the sums of exponents are

   $$
   \begin{array}{c|rrrrr}
       &G_2&F_4&E_6&E_7&E_8\\ \hline
       \text{sum}&14&52&78&133&248 .
   \end{array}
   $$

   For ${}^{2}B_2,{}^{2}G_2,{}^{2}F_4,{}^{3}D_4,{}^{2}E_6$ the corresponding sums are $5,7,26,28,78$. Even a factor of $3$ for each of eight terms would give $3^8 q^{248}\le q^{512}$. In the permutation-degree column, each untwisted entry contains a factor $(q^e-1)/(q-1)$ with $e\ge2$. For the twisted entries use respectively $q^2+1$, $q^3+1$, the factor $q+1$ in the next two entries, and $(q^{12}-1)/(q-1)$ in the last entry. The remaining factors are at least one. This yields the second inequality.

   For $G_2(3),G_2(4)$ and the Tits group ${}^{2}F_4(2)'$, the respective orders are $4245696$, $251596800$ and $17971200$ by [Atlas](../references.md#references::ref::Atlas). The last is $2^{11}3^3 5^2\cdot13$. Among the sporadic groups the largest order is the Monster's, of binary length $180$. Thus all these isolated groups have $\log|T|<256$.

   In the family range we obtain $\omega(T)\le\log|T|\le512\log q\le512\log\mu(T)$. For the isolated groups use $\mu(T)\ge2$. Both estimates imply the claimed price bound. $\blacksquare$

---

## The classes and the induction hypothesis

<a id="7_height/1_prices::def::height_data"></a>`def::height_data` << [def::price](#7_height/1_prices::def::price)

**Definition (Height classes).**
Put $\mathcal C_0=\{1\}$. For $j\ge1$, a group $P$ is in $\mathcal C_j$ if there is $F\trianglelefteq P$ with the following properties.

1. The quotient $P/F$ is in $\mathcal C_{j-1}$.
2. There is a product $F=Z\times\prod_T F_T$, where $Z$ is abelian and $F_T=T^{r_T}$ for distinct nonabelian simple types with $\omega(T)\le j$.
3. For each such type the indicated image of $P$ belongs to $\mathcal C_{j-\omega(T)}$. For type I take conjugation on $F_T$ modulo its inner automorphisms. For type II take only the permutation on its simple direct factors.

Let $h(P)$ be the least such $j$. The classes are nested, using $F=1$. The height is finite by induction on order using a minimal normal subgroup as $F$. The necessary action in part 3 factors through the quotient by that subgroup. A solvable group has height at most its derived length, using abelian witnesses. For a nonabelian simple $T$ the definition gives $h(T^r)\le\omega(T)$.

For example, if a witness contains a power $T^r$, the quotient by the whole witness has one less unit of height available. The action on the $r$ factors has a potentially tighter allowance $j-\omega(T)$. For type I this action also records the induced outer automorphisms. When $j=\omega(T)$ the recorded action must be trivial. The witness need not be a direct factor of $P$.

---

<a id="7_height/1_prices::def::induction"></a>`def::induction` << [def::height_data](#7_height/1_prices::def::height_data), [1_groups/4_mass::def::mass](../1_groups/4_mass.md#1_groups/4_mass::def::mass)

**Definition (Inductive range).**
At an integer $j\ge1$ write $\mathcal I(j)$ for the following assertions already available through level $j-1$.

- Each $\mathcal C_i$ for $0\le i<j$ is closed under sections and finite products. Each group there has a characteristic witness at every positive such level where it belongs.
- If $N\trianglelefteq P$ and $h(N)+h(P/N)\le j-1$, then $h(P)\le h(N)+h(P/N)$.
- Whenever $\tau_0(P)\le j-1$, $h(P)\le\tau_0(P)$.

These assertions hold for $j=1$ since only the trivial group is involved. The range condition prevents using closure at the level being proved.
