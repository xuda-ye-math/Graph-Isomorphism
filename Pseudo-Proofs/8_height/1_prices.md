---
namespace: 8_height/1_prices
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/4_mass.md
---

# Prices of simple groups and the height filtration

A height witness will remove an abelian group and several products of simple groups in one layer. We use the additive mass<sup>[mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass)</sup> and assign each simple group a price. The price $\varpi(T)$ measures how many levels must be reserved for the action on that type. It depends only on the order and, for an alternating type, its natural degree. In particular the same price rule covers all nonalternating families. For background on family-specific permutation degrees see [Grizzard](../references.md#references::ref::Grizzard).

The height price $\varpi(T)$, the additive mass $\tau(T)$ and the log order $\log|T|$ enter different estimates. In particular $\log\beta(G)$ from [parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters) counts the last quantity on all nonabelian factors of $G$ with multiplicity.

## The price of a simple group

<a id="8_height/1_prices::def::price"></a>`def::price` << [2_groups/4_mass::def::mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass)

**Definition (Two classes of prices).**
Fix
$$
 C_* =2^{27},\qquad C_{\rm alt}=2^{44},\qquad c_{\rm out}=4,
 \qquad \lambda=1-2^{-10},\qquad \lambda_2=1-2^{-20}.
$$
For a nonabelian simple group $T$ write $\mu(T)$ for its least proper subgroup index. For nonalternating $T$ put $u=\lfloor\log |T|\rfloor=\tau_0(T)$ and
$$
                     \varpi(T)=\min\{u,\lfloor\sqrt{C_*^2 u}\rfloor\}.
$$
For $t\ge2$ let $k=\lfloor\log t\rfloor$ and write $t=2^k+w$ with $0\le w<2^k$. Define
$$
       \chi(t)=k+\frac{w}{2^k},\qquad
       B(t)=\left\lfloor C_{\rm alt}\bigl(\chi(t)-1/2\bigr)\right\rfloor .
$$
For $T=A_t$ with $t\ge5$ take $\varpi(T)=\min\{\tau_0(T),B(t)\}$. Use type I for a nonalternating $T$ when $\varpi(T)=\tau_0(T)$, and for $A_t$ when $\tau_0(A_t)+3\le B(t)$. Use type II in the remaining cases. Each price is a positive integer.

A type I action must record the outer automorphisms as well as the positions. The three-unit margin for alternating groups leaves room to record signs when a type II factor is restricted to a smaller type I support. The purpose of $\chi$ is to preserve the estimates under passage to blocks while allowing the price to be read from binary digits.

---

<a id="8_height/1_prices::lem::dyadic"></a>`lem::dyadic` << [def::price](#8_height/1_prices::def::price)

**Lemma (A binary scale for blocks).**
For integers $2\le s\le t$ and $a,b\ge2$,
$$
 \begin{aligned}
    \log t-1 &\le\chi(t)\le\log t,\\
    \chi(t)-\chi(s)&\ge (t-s)/t,\\
    \chi(ab)&\ge\chi(a)+\chi(b).
 \end{aligned}
$$
In particular $B$ is nondecreasing and $B(a)+B(b)\le B(ab)-C_{\rm alt}/2$.

**Proof.**

The lower bound follows from $k\le\chi(t)$ and the upper bound from $\log(1+x)\ge x$ on $[0,1]$ by concavity. On the interval from $2^k$ to $2^{k+1}$ every unit increment of $\chi$ is $2^{-k}$, including the last one. For increments from $s$ to $t$ this is at least $1/t$. Sum them.

Write $a=2^i(1+x)$ and $b=2^j(1+y)$ with $0\le x,y<1$. The difference $\chi(ab)-\chi(a)-\chi(b)$ is
$$
 \begin{cases}
   xy & (1+x)(1+y)<2,\\
   (1-x)(1-y)/2 & (1+x)(1+y)\ge2.
 \end{cases}
$$
Both expressions are nonnegative. Subtracting $1/2$ in each of two summands leaves a margin of $1/2$ compared with subtracting it once. Multiply by $C_{\rm alt}$ and take floors, using that $C_{\rm alt}/2$ is an integer. $\blacksquare$

---

<a id="8_height/1_prices::lem::crossing"></a>`lem::crossing` << [def::price](#8_height/1_prices::def::price)

**Lemma (Alternating price gap).**
The alternating price is nondecreasing. If $A_t$ has type II then
$$
           t>2^{41},\qquad B(t)-2\le\varpi(A_t)\le B(t) .
$$
For such a type II degree $t$ and every $\lambda t<s\le t$ one has $\tau(A_s)=10s-13$. For the same $t$, if $5\le s<t$ and either $A_s$ has type I or $s\le\lambda_2t$, then
$$
                        \varpi(A_s)+3\le\varpi(A_t).
$$

**Proof.**

1. **Size.** Both terms in the minimum are nondecreasing by [dyadic](#8_height/1_prices::lem::dyadic) and the mass formula. If $A_t$ has type II then
   $$
       10(t-1)\ge\tau_0(A_t)+3>B(t)\ge 3C_{\rm alt}/2 ,
   $$
   since $\chi(t)\ge2$ for $t\ge5$. Hence $t>2^{41}$ and, by integrality, $\tau_0(A_t)\ge B(t)-2$. Taking the minimum with $B(t)$ preserves the latter lower bound. For $s>\lambda t$ we have $s>2^{40}$. The largest $\lfloor s/2\rfloor$ factors of $s!$ give
   $$
               \log(s!/2)\ge \lfloor s/2\rfloor(\log s-1)-1>10s ,
   $$
   so the linear cap supplies $\tau(A_s)$.

2. **Gap.** We need to bound $\varpi(A_s)+3$ by **both** terms of the minimum defining $\varpi(A_t)$. First, the cap in $\tau(A_t)$ grows by ten from degree $t-1$ and the log order grows by $\log t>3$. Hence $\varpi(A_s)+3\le\tau_0(A_s)+3\le\tau_0(A_t)$.

   Second, if $A_s$ has type I then $\varpi(A_s)+3\le B(s)\le B(t)$. If $s\le\lambda_2 t$, use [dyadic](#8_height/1_prices::lem::dyadic) to get
   $$
       B(t)-B(s)\ge C_{\rm alt}(t-s)/t-1
                   \ge 2^{44}2^{-20}-1>3 .
   $$
   Hence $\varpi(A_s)+3\le B(t)$ in both cases. $\blacksquare$

---

<a id="8_height/1_prices::lem::nonalternating"></a>`lem::nonalternating` << [def::price](#8_height/1_prices::def::price)

**Lemma (Size and price).**
For every nonabelian simple group $T$ put $n=\log |T|$. Then
$$
          \varpi(T)\le \min(n,C_*\sqrt n),\qquad
          \varpi(A_t)\le 2^{25}\sqrt{\log|A_t|}.
$$
For nonalternating $T$ we have $n\le512\log^2\mu(T)$ and $\varpi(T)\le2^{32}\log\mu(T)$. If in addition $T$ has type II, then
$$
                    n>C_*^2,\qquad C_*\sqrt n-2\le\varpi(T).
$$

**Proof.**

The integral mass bounds the price by $n$. For $t\ge5$ the last $\lceil t/2\rceil$ factors of $t!$ are at least $t/2$ and the remaining product is at least two. Hence $\log|A_t|\ge(t/4)\log t$. Using [dyadic](#8_height/1_prices::lem::dyadic) and multiplying the two upper bounds on the alternating price gives
$$
          \varpi(A_t)^2\le 10t\,C_{\rm alt}\log t
                     \le40 C_{\rm alt}\log|A_t|<2^{50}\log|A_t|.
$$
For all other types the square-root upper bound follows from the definition. Apply [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters) to the faithful action on cosets of a minimum-index subgroup. Since $C_*\sqrt{512}<2^{32}$ this proves the estimate in terms of $\mu(T)$.

If $u\le C_*^2$ then the square root is at least $u$, giving type I. Otherwise
$$
       C_*(\sqrt n-\sqrt u)=\frac{C_*(n-u)}{\sqrt n+\sqrt u}<1 .
$$
Taking the integer part loses less than one more. $\blacksquare$

---

## The classes and the induction hypothesis

<a id="8_height/1_prices::def::height_data"></a>`def::height_data` << [def::price](#8_height/1_prices::def::price)

**Definition (Height classes).**
Put $\mathcal C_0=\{1\}$. For $j\ge1$, a group $P$ is in $\mathcal C_j$ if there is $F\trianglelefteq P$ with the following properties.

1. The quotient $P/F$ is in $\mathcal C_{j-1}$.
2. There is a product $F=Z\times\prod_T F_T$, where $Z$ is abelian and $F_T=T^{r_T}$ for distinct nonabelian simple types with $\varpi(T)\le j$.
3. For each such type the indicated image of $P$ belongs to $\mathcal C_{j-\varpi(T)}$. For type I take conjugation on $F_T$ modulo its inner automorphisms. For type II take only the permutation on its simple direct factors.

Let $h(P)$ be the least such $j$. The classes are nested, using $F=1$. The height is finite by induction on order using a minimal normal subgroup as $F$. The necessary action in part 3 factors through the quotient by that subgroup. A solvable group has height at most its derived length, using abelian witnesses. For a nonabelian simple $T$ the definition gives $h(T^r)\le\varpi(T)$.

For example, if a witness contains a power $T^r$, the quotient by the whole witness has one less unit of height available. The action on the $r$ factors has a potentially tighter allowance $j-\varpi(T)$. For type I this action also records the induced outer automorphisms. When $j=\varpi(T)$ the recorded action must be trivial. The witness need not be a direct factor of $P$.

---

<a id="8_height/1_prices::def::induction"></a>`def::induction` << [def::height_data](#8_height/1_prices::def::height_data), [2_groups/4_mass::def::mass](../2_groups/4_mass.md#2_groups/4_mass::def::mass)

**Definition (Inductive range).**
At an integer $j\ge1$ write $\mathcal I(j)$ for the following assertions already available through level $j-1$.

- Each $\mathcal C_i$ for $0\le i<j$ is closed under sections and finite products. Each group there has a characteristic witness at every positive such level where it belongs.
- If $N\trianglelefteq P$ and $h(N)+h(P/N)\le j-1$, then $h(P)\le h(N)+h(P/N)$.
- Whenever $\tau_0(P)\le j-1$, $h(P)\le\tau_0(P)$.

These assertions hold for $j=1$ since only the trivial group is involved. The range condition prevents using closure at the level being proved.
