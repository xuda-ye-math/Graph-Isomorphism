---
namespace: 2_groups/3_services
imports:
  - ../1_model/1_target.md
  - ../1_model/2_machine.md
  - 1_presentations.md
  - 2_sections.md
---

# Quotient algorithms and short wreath products

We separate local work from the number and size of intersection requests. In the group algorithms $d\ge5$ denotes the internal degree bound and $p$ a field characteristic.

## Cost scales and small faithful domains

<a id="2_groups/3_services::def::sizes"></a>`def::sizes` << [2_groups/1_presentations::def::string_bound](1_presentations.md#2_groups/1_presentations::def::string_bound), [2_groups/1_presentations::def::presentation](1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::composition](1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/1_presentations::def::parameters](1_presentations.md#2_groups/1_presentations::def::parameters), [1_model/2_machine::def::dialogue](../1_model/2_machine.md#1_model/2_machine::def::dialogue)

**Definition (Parameter estimates).**
Fix $d\ge5$ and let $N\ge16$ bound the explicit input measure, including $d$, the permutation degrees, all explicit dimensions and $p$ by value when working over a field of characteristic $p$. Use the class $\widehat\Gamma_d$, including its restriction on prime cyclic factors. The denominator of a presentation can be arbitrary. Define
$$
    r_d=\lceil\log(d+2)\rceil,\qquad \mathfrak{q}_d=2^{r_d^2},\qquad \mathfrak{s}(d,N)=(d+2)(1+\lceil\log N\rceil).
$$
For a relative calculation separate local work, the number of external requests and the maximum length of one request, in this order as in [dialogue](../1_model/2_machine.md#1_model/2_machine::def::dialogue). A request is a full coset intersection as in [intersection](1_presentations.md#2_groups/1_presentations::def::intersection) unless a table is specified. Restricting to a section uses full preimages by [cosets](1_presentations.md#2_groups/1_presentations::lem::cosets). Write $\eta=\eta_d$ as in [parameters](1_presentations.md#2_groups/1_presentations::def::parameters) unless a local bound is specified.

Use a fixed local exponent $\mathsf F(d)$ and a supplied algorithm satisfying [string_bound](1_presentations.md#2_groups/1_presentations::def::string_bound). Use [binary](1_presentations.md#2_groups/1_presentations::lem::binary) for full cosets. Take the exponent $\nu$ so that $r_d^\nu=O(\mathsf F(d))$. For the single-exponential theorem take
$$
                \mathsf F(d)=d,\qquad \nu=3 .
$$
The enumeration argument takes $(d\log(d+2),3)$. The more restrictive choice $(r_d^2,2)$ is useful in other specializations. Each choice satisfies the growth condition by [absorb](1_presentations.md#2_groups/1_presentations::lem::absorb).

Say the **count parameter** of a call is $d\le a\le N$ when its three estimates have the form
$$
        \bigl(2^{O(\mathsf F(d))}N^{O(1)},\
                   (a+2)^{O(1)},\ (\mathfrak q_d N)^{O(1)}\bigr).
$$
Each use specifies $a$ independently of the length of a record. Counts of continuing calls will use the original cover degrees, dimensions or row counts. The factor $\mathfrak q_d$ is allowed in a list constructed locally. Enumerating this list gives no license to make one external call per entry. For calculations completed entirely inside a node only the total time matters. All exponents are absolute once the implementation is fixed.

A **local domain** for a nonabelian simple composition factor $T$ of a group in $\Gamma_d$ will mean
$$
 \Delta(T)=
 \begin{cases}
 \{1,\ldots,j\} & T\simeq A_j,\ j\ge7,\\
 T & \text{otherwise}.
 \end{cases}
$$
A choice of isomorphism is part of the construction in the first case. The local domain $\Delta(T)$ may have $\mathfrak{q}_d^{O(1)}$ points. For the squared-logarithm rate this bound alone does not justify a direct binary string test. The linear rate allows such a test.

---

<a id="2_groups/3_services::lem::short_price"></a>`lem::short_price` << [def::sizes](#2_groups/3_services::def::sizes)

**Lemma (Short records and binary tests).**
Every fixed polynomial in $\mathfrak q_d,N$ is bounded by $2^{O(d)}N^{O(1)}$. For fixed positive integers $j,k$,
$$
 m\le\mathfrak q_d^k(1+\lceil\log N\rceil)^k
 \quad\Longrightarrow\quad
 \log^j(m^2+2)=O_{j,k}(d+\log N).
$$
In particular this applies to $m\le\mathfrak s(d,N)^k$. A test of cost $2^{O(\log^j(m^2+2))}(\mathfrak q_d N)^{O(1)}$ therefore fits the linear rate for any one fixed power $j$.

**Proof.**
By [absorb](1_presentations.md#2_groups/1_presentations::lem::absorb), $r_d^{2j}=O_j(d)$, in particular $r_d^2=O(d)$. This proves the polynomial assertion. Since $d+2\le 2^{r_d}\le\mathfrak q_d$, the second range includes the stated special case. For $x=\lceil\log N\rceil$,
$$
 \log(m^2+2)\le 2+2k\bigl(r_d^2+\log(1+x)\bigr).
$$
Bound the $j$-th power by $3^j$ times the largest $j$-th power of the three terms. The same absorption estimate gives $\log^j(1+x)=O_j(x)$, and $x=O(\log N)$. This argument bounds the cost of one invocation. A record of polynomial length in $N$ alone need not be a short domain for such a test. $\blacksquare$

---

<a id="2_groups/3_services::lem::enumeration_price"></a>`lem::enumeration_price` << [def::sizes](#2_groups/3_services::def::sizes), [1_model/1_target::def::rate](../1_model/1_target.md#1_model/1_target::def::rate)

**Lemma (Additional allowance for enumeration).**
The [short-record estimates](#2_groups/3_services::lem::short_price) hold with $\mathsf E(d)$ in place of $d$ on the right. A faithful permutation group on $t\le k d$ points has at most $2^{O_k(\mathsf E(d))}$ elements. At the linear rate a factorial scan is justified, for instance, when $t\lceil\log(t+2)\rceil\le k(d+\lceil\log N\rceil)$.

**Proof.**
We have $d\le\mathsf E(d)$ and $t!\le(t+2)^t$. In the first case $t\log(t+2)\le k d\log(kd+2)=O_k(\mathsf E(d))$. In the second the stated hypothesis bounds that exponent directly. The group on zero letters costs one choice. For general $t=d$ even the last $\lfloor d/2\rfloor$ factors of $d!$ contribute at least $(d/2)^{\lfloor d/2\rfloor}$, so the first estimate cannot supply the second when $N=d\ge16$. $\blacksquare$

---

<a id="2_groups/3_services::lem::rates"></a>`lem::rates` << [def::sizes](#2_groups/3_services::def::sizes), [1_model/2_machine::def::dialogue](../1_model/2_machine.md#1_model/2_machine::def::dialogue)

**Lemma (Fixed compositions).**
A fixed number of substitutions preserves the three bounds in [sizes](#2_groups/3_services::def::sizes) if the intermediate record lengths are $(\mathfrak q_d N)^{O(1)}$ and each next count parameter is polynomial in the original $a+2$. A degree bounded by a fixed power of $\mathfrak{s}(d,N)$ remains so.

**Proof.**

For $N'\le C\mathfrak{q}_d^uN^v$ a bound $\mathfrak{q}_d^h(N')^k$ becomes at most $C^k\mathfrak{q}_d^{h+uk}N^{vk}$. Also $1+\log N'=O(1+r_d^2+\log N)$, giving $\mathfrak{s}(d,N')\le\mathfrak{s}(d,N)^{O(1)}$. To bound the work assume $a$ at most polynomial in $\mathfrak q_d N$, as one may by taking $N$ to include the dimensions, degrees and row counts. The factor $\mathfrak q_d^{O(1)}$ is absorbed by $2^{O(\mathsf F(d))}$.

Apply [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) to multiply the occurrence counts, using $(a+2)^{O(1)}$ at each interface. Add the work once for each occurrence. This proves the assertion for one substitution and hence for any fixed number. A recursion of unbounded depth needs a separate count. $\blacksquare$

---

<a id="2_groups/3_services::lem::primitive_order"></a>`lem::primitive_order`

**Lemma (Two alternatives for a primitive group).**
For a primitive group $D\le S_s$ of degree $s\ge2$, either $\log|D|\le512\log^2 s$, or there are $v\ge5$ and $1\le r\le\log s$ such that
$$
                 A_v^r\ \le\ D\ \le\ S_v\wr S_r .
$$
Here $A_v^r$ is normal in $D$. In the second alternative, if $D$ does not contain $A_s$ then $v\le2\sqrt s$.

**Proof.**

Apply [Maroti](../references.md#references::ref::Maroti) to this primitive action. The four Mathieu actions have degree at most 24 and the remaining order case has $|D|\le s^{1+\log s}$. Both satisfy the first bound. In the product action the degree is $s=\binom vk^r$ for $1\le k\le v/2$, after complementing subsets if necessary. Thus $r\le\log s$. If $v\le4$ then $\log|D|\le r\log(24)+r\log r\le512\log^2 s$. Otherwise the indicated alternating product is normal. For $r\ge2$ one has $s\ge v^2$. For $r=1$, $k=1$ would give the natural action containing $A_s$, and $k\ge2$ gives $s\ge\binom v2\ge v^2/4$. $\blacksquare$

---

<a id="2_groups/3_services::lem::letters"></a>`lem::letters` << [def::sizes](#2_groups/3_services::def::sizes)

**Lemma (Faithful automorphism action).**
For a nonabelian simple section $T$ of a group in $\Gamma_d$, the group $\operatorname{Aut}(T)$ acts faithfully on $\Delta(T)$ and
$$
 \log|\Delta(T)|\le512\log^2(d+2).
$$
For a simple group outside the family $A_j$ with $j\ge7$ one also has $\log|T|\le512\log^2\mu(T)$, where $\mu(T)$ is its least proper subgroup index.

**Proof.**

1. **Faithfulness.** For $j\ge7$ use [outer](2_sections.md#2_groups/2_sections::lem::outer). Conjugation on $A_j$ by the symmetric group is faithful, since centralizing all three-cycles fixes their supports and hence every letter. For every other group the action on its elements is faithful by definition.

2. **Size bounds.** For $A_j$ we have $j\le d$ by comparison of orders. Otherwise the action on cosets of a subgroup of index $v=\mu(T)\le d$ is faithful and primitive. Treat $A_5,A_6$ directly.

   Apply [primitive_order](#2_groups/3_services::lem::primitive_order). If $T$ has a normal subgroup $A_m^r$ with $m\ge5$ and $r\ge1$, simplicity forces $r=1$ and $T\simeq A_m$. Thus the first bound holds for every nonalternating $T$, giving the result. $\blacksquare$

---

<a id="2_groups/3_services::lem::basic"></a>`lem::basic` << [def::sizes](#2_groups/3_services::def::sizes)

**Lemma (Algorithms on quotients).**
All algorithms below are deterministic.

1. On permutation quotients the following operations take polynomial time in the explicit data. Compute chief and composition series, the solvable radical, Sylow subgroups, normalizers of Sylow subgroups of normal subgroups, linear kernels and centralizers of normalized sections. Inside a nontrivial normal subgroup find one minimal normal subgroup of the ambient group. In a group with trivial solvable radical list all minimal normal subgroups and decompose each into simple direct factors. For $K\trianglelefteq H$ compute a supplement meeting $K$ in a nilpotent subgroup. Compute a solvable subgroup of $H$ of index at most $\beta(H)$.
2. A nonabelian simple section $T$ in $\Gamma_d$ and its automorphisms have the action on $\Delta(T)$ of degree $\mathfrak{q}_d^{O(1)}$. All identifications and actions needed between copies are computable in $\mathfrak{q}_d^{O(1)}N^{O(1)}$ time.
3. On a faithful domain of degree at most $\mathfrak{s}(d,N)^{O(1)}$, binary string transport, diagonal tests and internal intersection take $2^{O(\mathsf F(d))}N^{O(1)}$ time, including pullback.

**Proof.**

1. **Operations.** Use [sift](1_presentations.md#2_groups/1_presentations::lem::sift) and the chief series, composition series and Sylow algorithms of [KL](../references.md#references::ref::KL). Their inputs are a permutation cover and its normal denominator. The series are returned as generating lists on the cover. The intersections below involve a subgroup normalized by the other or are charged as separate requests.

   To find a minimal normal subgroup inside $1\ne K\trianglelefteq H$, take the first term $H_i$ of an ascending chief series with $K\cap H_i\ne1$. The map

   $$
          K\cap H_i\longrightarrow H_i/H_{i-1}
   $$

   has kernel $K\cap H_{i-1}=1$. Its image is nontrivial and normal under $H$, hence the entire chief factor. A smaller nontrivial $H$-normal subgroup would also map onto that factor, contradicting injectivity. Use [maps](1_presentations.md#2_groups/1_presentations::lem::maps) for normalized intersections, quotient lifts and elementary abelian coordinates.

   **Kernels and centralizers.** For a linear action of $L/D$, compose it with $L\to L/D$ and use the linear-kernel algorithm of [LM](../references.md#references::ref::LM) on the permutation group $L$. Its answer contains $D$ and so represents the desired quotient kernel. The algorithm for this operation allows arbitrary permutation groups.

   Suppose $H$ normalizes both $A$ and $B$ with $B\trianglelefteq A$. In $\langle H,A\rangle/B$, the subgroup $HB/B$ normalizes $A/B$. Use the centralizer algorithm of [KL](../references.md#references::ref::KL), also stated in [LM](../references.md#references::ref::LM), to compute $C_{HB/B}(A/B)$. Pull it back along $H\to HB/B$. The result consists exactly of $h\in H$ with $[h,a]\in B$ for every $a\in A$. In particular the computation does not ask for a normalizer of an arbitrary subgroup.

   **Solvable radical.** Let $D$ be the intersection of the centralizers of all nonabelian chief factors $U/V$ in the series. If there are none, put $D=H$. Each solvable normal subgroup $R$ centralizes every such factor, since $[R,U]\le R\cap U$ and the latter has solvable normal image in $U/V$, hence trivial image. Conversely, the image of $D\cap U$ lies in $Z(U/V)=1$ at each such factor. Intersecting the chief series with $D$ thus leaves only abelian factors. Thus $D$ is the solvable radical.

   **Listing in the radical-free case.** Each minimal normal subgroup is then a direct product of nonabelian simple groups. Starting with $C=H$, find one such subgroup $M$ inside $C$ while $C\ne1$, then replace $C$ by $C\cap C_H(M)$. The new $C$ is normal in $H$ and strictly smaller because $M$ is centerless. Distinct minimal normal subgroups commute, so every unlisted one remains in $C$. This gives all of them in at most $\log|H|$ steps.

   Inside each $M$ find a minimal normal subgroup of $M$ itself. It is one simple factor by the normal subgroup argument of [diagonals](2_sections.md#2_groups/2_sections::lem::diagonals). Its $H$-conjugates are all the factors by minimality of $M$, and their orbit has size at most $\log|M|$. The radical-free hypothesis matters here. The group $C_2^m$ has $2^m-1$ minimal normal subgroups even in a permutation representation of degree $2m$.

   **Supplements.** Start with $J=H$ and maintain $JK=H$. At each step $L=J\cap K$ is normal in $J$. Test one Sylow subgroup in $L$ for each prime divisor of $|L|$. Trial division through the cover degree suffices since $|L|$ divides the factorial of that degree. If every selected subgroup is normal in $L$, all Sylow subgroups are normal by conjugacy and $L$ is nilpotent.

   Otherwise choose a tested $Q$ not normal in $L$. Use [KL](../references.md#references::ref::KL) to find $N_J(Q)$, allowed precisely because $Q$ is Sylow in a **normal** subgroup of $J$. For $j\in J$ the subgroup $Q^j$ is another Sylow subgroup of $L$. Choose $l\in L$ with $Q^j=Q^l$. Then $jl^{-1}\in N_J(Q)$, so

   $$
           J=N_J(Q)L,\qquad N_J(Q)K=JK=H.
   $$

   Replace $J$ by the proper subgroup $N_J(Q)$. Each replacement at least halves its order, giving at most $\log|H|$ steps.

   To find a solvable subgroup, work down a chief series from the trivial quotient. Across an abelian factor take the full preimage. Across a nonabelian factor take the preceding supplement inside the preimage. It is solvable by its nilpotent kernel and solvable quotient, with index cost at most the order of this factor. The product of the charges is at most $\beta(H)$. Arbitrary coset intersection remains a separate request.

2. **Simple groups.** Apply [KL](../references.md#references::ref::KL) to a nonabelian simple section $T$. The composition-factor algorithm gives a faithful permutation action of degree $b$ at most the cover degree, including the images of the generators. The recognition algorithm identifies the abstract type. These are separate operations. We still need the specific action on $\Delta(T)$.

   For $T\simeq A_j$ with $j\ge7$ we have $j\le d$. In bounded cases with exceptional names one can compare multiplication tables as below. Order alone is insufficient, since distinct simple types may have equal orders.

   If $|T|>b^8$, recover the natural action by the replacement theorem of [Kantor](../references.md#references::ref::Kantor), as described in [LM](../references.md#references::ref::LM). Otherwise list both $T$ and $A_j$ and form their multiplication tables in time polynomial in $b$. Find a generating pair in $T$ by enumeration<sup>[GK](../references.md#references::ref::GK)</sup>. Try all pairs of images, extending along the generators and checking the resulting bijection against the two tables. This gives an isomorphism and hence the natural action in the small case.

   An isomorphism between the two identified alternating factors is conjugation by a unique permutation by [outer](2_sections.md#2_groups/2_sections::lem::outer). Try the image of one letter and propagate it under the given generators, checking the permutation obtained. This takes polynomial time in $d$ and the explicit data.

   In every other case $|T|\le \mathfrak{q}_d^{512}$ by [letters](#2_groups/3_services::lem::letters). Use the elements of $T$ themselves as points, enumerating by generators. Generating pairs exist by [GK](../references.md#references::ref::GK). Testing the two images of one such pair and verifying the products suffices to find an isomorphism between two copies. This also permits listing the automorphisms. The alternating case uses a table only for $|T|\le b^8$.

3. **Diagonal.** At faithful degree $m\le\mathfrak{s}(d,N)^{O(1)}$ apply [binary](1_presentations.md#2_groups/1_presentations::lem::binary) or [product](1_presentations.md#2_groups/1_presentations::lem::product) with the choice of [sizes](#2_groups/3_services::def::sizes). The diagonal on a square uses at most $m^2$ positions. By [absorb](1_presentations.md#2_groups/1_presentations::lem::absorb),
   $$
       \log^\nu(m^2+2)
            =O\bigl(r_d^\nu+\log^\nu(2+\log N)\bigr)
            =O(\mathsf F(d)+\log N).
   $$
   Reading, compressing and lifting polynomially many records of size polynomial in $m,N$ fits the same time allowance.

   An internal intersection of $Au$ and $Bv$ on this domain is obtained by imposing the diagonal on $(A\times B)(u,v)$, then projecting. For a correlated pair coset use its actual subgroup in the string call. In both cases lift the entire answer by [cosets](1_presentations.md#2_groups/1_presentations::lem::cosets). $\blacksquare$

---

## A short request for a table

<a id="2_groups/3_services::def::wreath"></a>`def::wreath` << [def::sizes](#2_groups/3_services::def::sizes)

**Definition (Short wreath product).**
For a group $H\in\widehat\Gamma_d$ let a request of short length over $H$ be intersection in a section of
$$
                   (H\times Z)\wr W,\qquad W\le S_q,\qquad 1\le q\le (d+2)^{O(1)},
$$
where $W,Z\in\widehat\Gamma_d$ and $Z$ has a supplied faithful domain of degree $\mathfrak{s}(d,N)^{O(1)}$. The group $Z$ can be trivial. Take $W=S_q$ when $q\le d$ if desired. For $q>d$ we will supply an actual row group in the required class.

The base is a product of $q$ independent copies, so [section](1_presentations.md#2_groups/1_presentations::lem::section) applies to its extension by $W$. Wreath products use the imprimitive action. A tuple of local maps $(u_i)_{i\in I}$ followed by a permutation $\pi$ of $I$ multiplies a second such pair $(v,\sigma)$ to give local maps $u_i v_{i^\pi}$ and permutation $\pi\sigma$.

In lifting over a subgroup $H_1\le H$ with denominator $H_2$, the group $(H_1/H_2)\wr W$ is the quotient of $H_1\wr W$ by $H_2^q$. More generally these products are represented on $q$ copies of the given covers, adjoining block points when necessary. The diagonal pairs of images in two such products keep the very same outer permutation.

---

<a id="2_groups/3_services::lem::one"></a>`lem::one` << [def::wreath](#2_groups/3_services::def::wreath), [2_groups/1_presentations::def::table](1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (One intersection for a table).**
A compatible table on $q\ge1$ rows for $H$ can be solved by a single intersection in $H\wr S_q$ and polynomial work. For $q\le d$ this is a request of short length. One may instead use $H\wr W$ for the actual row image $W$ at polynomial additional cost in the length of a supplied list of $W$. This gives a short request also for $q\le(d+2)^{O(1)}$ when $H\in\widehat\Gamma_d$. Both reductions apply in sections by taking full preimages.

**Proof.**

1. **Components.** Use two copies of the row set $I$ for the bipartite graph of nonempty entries. Every path of length three closes to a rectangle by ternary closure. Hence every component with an edge is complete bipartite. Reject components with different side sizes, including isolated vertices, since a solution induces a bijection.

   In each remaining component $c$ with sides $I_c,J_c$ choose an entry $T_{i_c j_c}=U_c z_c$ and elements $a_i\in T_{i j_c}$ and $b_j\in T_{i_c j}$. Then

   $$
                     T_{ij}=a_i z_c^{-1}U_c b_j .
   $$

   One inclusion follows by composing across the inverse of the chosen entry. For the reverse, $t\in T_{ij}$ implies $b_jt^{-1}a_i\in U_c z_c$, so $t$ belongs to the right-hand side. Write $x_i^{-1}=a_i z_c^{-1}$ and $y_j=b_j$.

2. **One wreath product.** Take $\tau$ sending each $I_c$ to $J_c$. The independent coordinate maps satisfying the entry condition from $i$ to its given image under the outer permutation form the coset

   $$
                x^{-1}\left(\prod_c U_c^{I_c}
                        \rtimes\prod_c S_{I_c}\right)\tau y.
   $$

   Indeed a map with outer permutation $\pi$ in this expression has local value $x_i^{-1}u_i y_{i^\pi}$ with $u_i\in U_c$. The indicated base subgroup is normalized by the product of the symmetric groups because they preserve the component assignment. The subgroups $U_c$ can be different for different components.

   Write $L$ for the subgroup between $x^{-1}$ and $\tau y$. Then $x^{-1}L\tau y=(x^{-1}Lx)(x^{-1}\tau y)$. Its source subgroup has generators obtained from generators of $U_c$ at each source row and within-component transpositions.

   For the restricted version search the list of $W$ for a $\tau$ with $I_c^\tau=J_c$ simultaneously for every $c$, rejecting if none exists. Form $W_0$ by listing the elements of $W$ fixing each $I_c$ setwise. Now the admissible top permutations are exactly $W_0\tau$. Replace the symmetric product in $L$ by $W_0$. This subgroup normalizes the independent base since it preserves each assignment of $U_c$. The same local calculation gives precisely the permitted independent choices.

3. **Pullback.** Intersect with the image of the injective map $h\mapsto ((h)_{i\in I},\pi(h))$, where $\pi$ is the actual row action. Projection of the answer to its common local value gives exactly the matches, including their full subgroup. Lift the inputs from a section as in [wreath](#2_groups/3_services::def::wreath) and [cosets](1_presentations.md#2_groups/1_presentations::lem::cosets). All operations are polynomial in the explicit data, including the supplied row-image list when used. $\blacksquare$

---

<a id="2_groups/3_services::lem::paired"></a>`lem::paired` << [def::wreath](#2_groups/3_services::def::wreath), [2_groups/1_presentations::def::intersection](1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Keeping the two projections coupled).**
An intersection in any section of $(H_1\times H_2)\wr W$ reduces to one intersection in $H_1\wr W$ and one intersection in $(H_2\wr W)^2$, with polynomial preparation. For the second call it suffices to handle a diagonal test.

**Proof.**

Take full preimages first. Map each element to its two wreath product projections, using its outer permutation in both. This is an injection, since the common permutation and every pair of local entries are recovered. Retain the images of the two actual input cosets in this subgroup. Apply [product](1_presentations.md#2_groups/1_presentations::lem::product) to the two projections. The second request acts on the paired coset left after the first test, including its correlation. Lifts stay on the original cover. $\blacksquare$
