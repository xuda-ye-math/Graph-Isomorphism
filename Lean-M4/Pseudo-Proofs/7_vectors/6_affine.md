---
namespace: 7_vectors/6_affine
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../3_algebra/4_affine.md
  - ../4_tables/4_match.md
  - ../6_auxiliary/18_algorithm.md
  - 1_slots.md
  - 4_sources.md
  - 5_entries.md
---

# Affine equations and the relative vector algorithm

A nonprincipal affine equation on a faithful simple module has a particularly rigid form. First separate the summands on which the simple factors act. Comparing two such summands may require a long list of inner automorphisms, but there will be only a polynomial number of comparisons in the dimension. We keep those two costs separate.

## The summands of a nonprincipal action

<a id="7_vectors/6_affine::lem::local_affine"></a>`lem::local_affine` << [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action), [7_vectors/1_slots::def::transport_data](1_slots.md#7_vectors/1_slots::def::transport_data)

**Lemma (Small affine component images).**
Let $L$ be a section of $G\in\widehat\Gamma_d$. Assume that the action of $L$ on $V$ and the cocycle $f$ satisfy the hypotheses of [unique_minimal](../3_algebra/4_affine.md#3_algebra/4_affine::lem::unique_minimal). Write $M=T_1\times\cdots\times T_r$ for the decomposition into nonabelian simple factors. There is a computable decomposition $V=\bigoplus_{j=1}^r V_j$, with summands permuted transitively by the linear action of $L$.

On each $V_j$ the affine image of the stabilizer $L_j$ of $T_j$, using the $j$-component of $f$, has order at most $2^{2\eta}$. The module $V_j$ is simple for $L_j$, and the affine action factors through its conjugation image on $T_j$.

**Proof.**

1. **Cohomology.** We give the direct-product cohomology argument needed here, related to [GKKL](../references.md#references::ref::GKKL). The restriction of $V$ to $M$ is semisimple by the translate argument. The support of a simple constituent is the set $J$ of indices acting nontrivially on it. Group the isotypic components by support into spaces $V_J$. The group $L$ is transitive on the supports that occur, since each orbit sum is an $L$-submodule. No support is empty, since $V^M=0$. For each $j\in J$ the fixed space of $T_j$ on $V_J$ is zero by normality of $T_j$ in $M$ and simplicity of the constituents.

   Suppose $|J|\ge 2$. Take $A=T_j$ for $j\in J$ and $B$ the product of all other factors. Both groups have zero fixed space on $V_J$. Restriction to $B$ is semisimple by the translate argument on each simple $M$-constituent. Apply both parts of [commuting_restriction](../3_algebra/4_affine.md#3_algebra/4_affine::lem::commuting_restriction) in $M$ to the $V_J$-component of $f|_M$. It is principal. Transitivity would give this conclusion for every support, contradicting [unique_minimal](../3_algebra/4_affine.md#3_algebra/4_affine::lem::unique_minimal).

2. **Singleton supports.** Thus all supports are singletons. They all occur by faithfulness. Write $V_j=V_{\{j\}}$. This space is the span of $v\bar t-v$ for $v\in V$ and $t$ in any generating list of $T_j$. Indeed these differences span the differences for all products by telescoping, and on each constituent supported on $j$ the difference space for $T_j$ is a nonzero $M$-submodule. Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) to find the factors, their generators and their stabilizers. A nonzero proper $L_j$-submodule in $V_j$ would give a nonzero proper $L$-submodule by summing its translates in the distinct summands. Hence $V_j$ is simple for $L_j$.

   For the spanning claim put $D_j=\sum_t V(\bar t-1)$ over the generating list. The identity $v(\overline{ab}-1)=(v\bar a)(\bar b-1)+v(\bar a-1)$ treats products, and $v(\bar a^{-1}-1)=-(v\bar a^{-1})(\bar a-1)$ treats inverses. Thus $D_j$ contains all the differences, including each difference within a single constituent. This gives the claimed computation of $V_j$ without a splitting field.

3. **Component cocycles.** Denote the component cocycle on $L_j$ by $f_j$. Its restriction to $T_j$ is nonprincipal. Otherwise the formula

   $$
          f(g^{-1}t g)=f(t)\bar g+f(g)-f(g)\overline{g^{-1}t g}
   $$

   shows by conjugacy that all the corresponding restrictions are principal. The other factors act trivially on $V_j$ and are perfect, so their component cocycles, which are additive homomorphisms there, vanish. Combining the principal restrictions would make $f|_M$ principal.

   More explicitly, if $g$ sends $j$ to $k$ and $f_j(t)=v\bar t-v$ on $T_j$, projection of the conjugacy formula to $V_k$ gives the principal cocycle there with defining vector $v\bar g-f(g)_k$. Thus one principal component would force each corresponding component to be principal. For a product of the commuting simple factors, the cocycle identity then gives the principal cocycle defined by the sum of these vectors.

4. **Centralizers.** Set $C=C_{L_j}(T_j)$. This subgroup is normal in $L_j$. If it acts nontrivially on $V_j$, its fixed space is zero and its restriction semisimple by simplicity for $L_j$. The second test of [commuting_restriction](../3_algebra/4_affine.md#3_algebra/4_affine::lem::commuting_restriction) contradicts the preceding paragraph. Thus it acts trivially. Commutativity now gives $f_j(C)\subseteq V_j^{T_j}=0$. The affine image factors through a subgroup of $\operatorname{Aut}(T_j)$, of order at most $|T_j|^2\le 2^{2\eta}$ by two-generation<sup>[GK](../references.md#references::ref::GK)</sup>. $\blacksquare$

---

## Comparing one pair of summands

<a id="7_vectors/6_affine::def::displacement"></a>`def::displacement` << [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Definition (Displacements).**
In an affine action write $D_x(t)=x^t-x=x(\bar t-1)+f(t)$ and $t^g=g^{-1}tg$.

---

<a id="7_vectors/6_affine::lem::conjugates"></a>`lem::conjugates` << [def::displacement](#7_vectors/6_affine::def::displacement), [7_vectors/5_entries::def::oracle](5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (A natural alternating summand).**
In [local_affine](#7_vectors/6_affine::lem::local_affine) suppose $T_i\simeq A_j$ with $j\ge7$. Let $\mathcal U$ be the three-cycles on its natural letters. In $L_i$ a comparison of two vectors $x,y\in V_i$ under the component affine action requires at most $|\mathcal U|^2$ ordinary comparisons on $V_i$ and one compatible table with $|\mathcal U|=2\binom j3$ rows. The module for each ordinary comparison is simple.

**Proof.**

1. **The rows.** Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) to construct the natural action and [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to express its three-cycles by the images of the factor generators. Evaluating these programs on the generators of $T_i$ recovers the required elements, since the action is faithful. By [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer) conjugation by $L_i$ permutes these cycles. The group $T_i$ they generate has zero fixed space on $V_i$ by [local_affine](#7_vectors/6_affine::lem::local_affine).

2. **Detection.** Let the superscript denote the component affine action. The affine terms cancel in differences, so
   $$
            D_x(t)\bar g=(x^t)^g-x^g=D_{x^g}(t^g).
   $$
   A solution satisfies $D_x(t)\bar g=D_y(t^g)$ for every row. Conversely these equalities imply $(x^g-y)(\bar u-1)=0$ for every $u\in\mathcal U$, hence $x^g=y$.

3. **The entries.** For $t,u\in\mathcal U$ compute the ordinary transporter of $D_x(t)$ to $D_y(u)$ in the full $L_i$. On a nonempty answer $Ar$ impose $t^g=u$ by a point transport under $A$ from $t$ to $u^{r^{-1}}$ and append $r$. The two conditions amount to carrying a pair by conjugation and the genuine linear action. They are compatible by composition and inversion. A common match is exactly the desired answer by step 2. Simplicity is needed only for $L_i$, before the row condition. $\blacksquare$

---

<a id="7_vectors/6_affine::lem::homogeneous"></a>`lem::homogeneous` << [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (An affine comparison on natural letters).**
Under [local_affine](#7_vectors/6_affine::lem::local_affine), suppose $T_i$ is a natural alternating factor on $j\ge7$ letters. A local equation $x\bar g+f_i(g)=y$ on $L_i$ can be solved as the empty set or a full coset in $2^{O(d)}N^{O(1)}$ bit operations without external requests.

**Proof.**
Use [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters) and [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) to work with the conjugation image $J_i\le S_j$ on $j\le d$ letters and lifts of its generators. The kernel $C_{L_i}(T_i)$ acts trivially and its component cocycle vanishes. Thus the following linear maps on $V_i\oplus\mathbb F_p$ depend only on the image in $J_i$,
$$
       (v,z)\longmapsto(v\bar g+z f_i(g),z).
$$
Composition in right-action order gives the map of $gh$ since $f_i(gh)=f_i(g)\bar h+f_i(h)$. In particular the map of $g^{-1}$ is the inverse.

Apply [span](../6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) with scalar algebra to the lines through $(x,1)$ and $(y,1)$. The last coordinate forces the proportionality factor to be one. Thus a successful label satisfies the affine equation, and every solution maps the first line onto the second. Take the full preimage of the resulting coset, adjoining the entire kernel to the lifted subgroup. If a preliminary arrow has moved the target back, restore that arrow on the right. The dimension increases by one and the single span calculation costs $2^{O(j)}N^{O(1)}$. This includes a failed comparison. $\blacksquare$

---

<a id="7_vectors/6_affine::prop::affine_table"></a>`prop::affine_table` << [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action), [7_vectors/5_entries::def::oracle](5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Proposition (A nonprincipal equation).**
Assume [local_affine](#7_vectors/6_affine::lem::local_affine) and the source bound of [oracle](5_entries.md#7_vectors/5_entries::def::oracle) on the linear action of $L$, with $u=\dim_{\mathbb F_p} V$. Given the ordinary algorithm, affine transport from $x$ to $y$ in $L$ requires $(u+d+2)^{O(1)}$ compatible tables, each with $(u+d+2)^{O(1)}$ rows. Each table has length $(\mathfrak q_d N)^{O(1)}$ and the total local work is $2^{O(\mathsf F(d))}N^{O(1)}$.

**Proof.**

1. **Transitions.** Use the summands of [local_affine](#7_vectors/6_affine::lem::local_affine). For $i^g=j$ define the arrow
   $$
        \phi_{i,g}:V_i\longrightarrow V_j,\qquad
                       v\longmapsto v\bar g+ f(g)_j .
   $$
   If $j^h=k$, then $f(gh)_k=f(g)_j\bar h+f(h)_k$. Thus following $\phi_{i,g}$ by $\phi_{j,h}$ gives $\phi_{i,gh}$. In particular inverses are the corresponding reverse arrows. Put in entry $(i,j)$ all $g$ with $i^g=j$ and $\phi_{i,g}(x_i)=y_j$. The entries are compatible and matching the table is equivalent to $x^g=y$.

2. **Local comparison.** Move $y_j$ back by the inverse arrow of a chosen transporter from $i$ to $j$. Work on $V_i$ in $L_i$. Outside the natural alternating family the action factors through the conjugation image $J_i\le\operatorname{Aut}(T_i)$ by [local_affine](#7_vectors/6_affine::lem::local_affine). Enumerate this actual image with lifts, using [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters) and [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic).

   Its size is at most $|T_i|^2\le\mathfrak q_d^{1024}$. Only an upper bound $\mathfrak q_d^k$ for some absolute $k$ is needed here. A larger fixed exponent from the family estimates preserves all three cost bounds. Evaluate the affine arrows on the lifts, group the successful ones in a single coset and pull it back with all of $C_{L_i}(T_i)$. No call leaves this scan. For a natural factor at the linear rate one may use [homogeneous](#7_vectors/6_affine::lem::homogeneous). For a rate that also covers the sharper specialization use [conjugates](#7_vectors/6_affine::lem::conjugates) on $L_i$ itself. Here too the full centralizer survives whenever a solution exists. Restore the chosen transporter on the right.

3. **Count.** There are at most $u$ summands, since every one is nonzero. Thus there are at most $u^2$ comparisons. The cycle method uses at most $\bigl(2\binom d3\bigr)^2$ ordinary calls and one cycle table per natural comparison. The homogeneous method completes each such comparison locally.

   The linear action on $V_i$ inherits the given source by [inherit](4_sources.md#7_vectors/4_sources::lem::inherit). Each ordinary call consequently has the bounds of [oracle](5_entries.md#7_vectors/5_entries::def::oracle) with dimension at most $u$. Add one table of summand arrows. These are polynomial counts in $u+d+2$, independently of the cost of listing the $J_i$. Compress each answer on the original cover and apply [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) to sum the local costs. $\blacksquare$

---

## Work and requests

<a id="7_vectors/6_affine::thm::vector"></a>`thm::vector` << [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action), [7_vectors/4_sources::def::source](4_sources.md#7_vectors/4_sources::def::source), [7_vectors/5_entries::def::oracle](5_entries.md#7_vectors/5_entries::def::oracle), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Theorem (Relative affine vector transport).**
Assume an implementation of ordinary transport with exponent $\mathsf F(d)$ as in [oracle](5_entries.md#7_vectors/5_entries::def::oracle). For an affine action of a section $H$ of $G\in\widehat\Gamma_d$ suppose the linear part has a permutation source of degree at most $(\mathfrak q_d N)^{O(1)}$. In prime-field dimension $u$ the full affine transporter takes $2^{O(\mathsf F(d))}N^{O(1)}$ local work and $(d+u+2)^{O(1)}$ short requests over $G$, each of length $(\mathfrak q_d N)^{O(1)}$.

**Proof.**

1. **Simple quotients.** Restrict scalars to the prime field. Apply [simple_quotients](../3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients) successively. In a current simple quotient compute the linear kernel $J$ by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Use [translation_kernel](../3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel). The full translation case gives a complete coset by additive corrections. Otherwise the affine action descends to the linear image $L=H_{\rm cur}/J$, faithful and simple on this quotient. Retain the map for the pullback.

2. **Faithful equation.** Test $f(g)=v\bar g-v$ by linear equations for $v$ on generators. A solution works on all words by the cocycle law. In this case $f(g)=w$ asks for ordinary transport of $v$ to $v+w$. Otherwise use [affine_table](#7_vectors/6_affine::prop::affine_table) from zero to $w$. By [inherit](4_sources.md#7_vectors/4_sources::lem::inherit) all ordinary calls retain the same source bound. Pull the answer back with the kernel, restrict the remaining equation to the returned subgroup and translate its target as in [simple_quotients](../3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients).

3. **One substitution.** The sum of the dimensions removed is at most $u$, even after adaptive restrictions. At most $u$ simple steps give in total $(d+u+2)^{O(1)}$ tables of polynomially many rows in $d+u+2$ by [oracle](5_entries.md#7_vectors/5_entries::def::oracle) and [affine_table](#7_vectors/6_affine::prop::affine_table). In dimension zero no table is needed. Substitute [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) once in each table, over the original $G$ by [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). This gives the stated count. Keep the original input size as a lower bound for later size measures and compress on the original cover after each return. By [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) the record sizes and sum of local costs satisfy the asserted bounds. $\blacksquare$
