---
namespace: 11_bounds/3_small
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../3_algebra/4_affine.md
  - ../7_vectors/4_sources.md
  - ../7_vectors/5_entries.md
  - ../7_vectors/6_affine.md
  - 2_linear.md
---

# From logarithmic order to faithful degree

We now bound the degrees of the requests needed for intersection in a quotient $H$. The number of points in its given cover enters the cost of preparation. The degree sent to the next solver will depend on the logarithm of the **quotient** order, even when this is much smaller than the degree of the cover.

## Agreement on a chief factor

<a id="11_bounds/3_small::def::pair_layer"></a>`def::pair_layer` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::composition](../2_groups/1_presentations.md#2_groups/1_presentations::def::composition)

**Definition (The current paired coset).**
Write $\pi:Y\to H$ for a permutation cover on $a\ge1$ points, with $H\in\widehat\Gamma_d$. Take two successive terms $D\trianglerighteq D'$ of a descending chief series of $H$. The current coset in $H^2$ consists of the pairs $(b,c)$ from the original two cosets satisfying $b^{-1}c\in D$. Our next test requires $b^{-1}c\in D'$. We keep the full coset after each test. If it is empty, the original intersection is empty.

---

<a id="11_bounds/3_small::lem::paired_source"></a>`lem::paired_source` << [def::pair_layer](#11_bounds/3_small::def::pair_layer), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action), [7_vectors/4_sources::def::source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source)

**Lemma (The two-copy source).**
If $D/D'$ is elementary abelian, the next test is affine transport on $D/D'$. The linear part on every retained subgroup of pairs has a permutation source on $2a$ points. This also supplies every simple quotient and its faithful image in the successive affine comparisons.

**Proof.**

On $D/D'$ let a pair agreeing modulo $D$ act by
$$
                zD'\longmapsto b^{-1}z c D'
                         =(z^b D')(b^{-1}cD').
$$
The set of all agreeing pairs is a subgroup containing both the representative and the homogeneous subgroup of the paired coset. These maps compose on the right and are well defined by normality of $D'$. They fix the identity class precisely in the required test. In additive coordinates the second factor is an offset and the linear part is conjugation by $b$. Move the target zero back by the inverse of the paired representative before solving on the homogeneous subgroup.

Use $Y\times Y$ on disjoint copies of its domain. It has the elementary normal section
$$
                \frac{\pi^{-1}(D)\times 1}{\pi^{-1}(D')\times 1}
                        \simeq D/D'.
$$
The first coordinate gives exactly the required linear action. Restrict to the full preimage of the actual subgroup of pairs, retaining any relations between its coordinates. By [inherit](../7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit), further subgroup restrictions, invariant subspaces, simple quotients and passage to the acting image preserve this source. It is not necessary to represent the offsets by conjugation. $\blacksquare$

---

<a id="11_bounds/3_small::lem::chief"></a>`lem::chief` << [def::pair_layer](#11_bounds/3_small::def::pair_layer), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle)

**Lemma (One chief factor).**
Assume [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle). In [pair_layer](#11_bounds/3_small::def::pair_layer) write $k=\lceil\log |D/D'|\rceil$. One can impose the next test using $(d+k+2)^{O(1)}$ faithful requests of degree at most
$$
                       (1+k)^2\mathfrak s(d,N)^{O(1)}
$$
and $2^{O(\mathsf F(d))}N^{O(1)}$ local work. The size $N$ includes the original cover.

**Proof.**

1. **Nonabelian factor.** For $D/D'=T^r$ with nonabelian simple $T$, compare the two conjugation actions on the layer. The discrepancy of the pair lies in $D$, and acts trivially there exactly if its class is in $Z(D/D')=1$. Thus agreement of the induced maps is equivalent to the next test. Use the actual image of $H$ on $r$ copies of $Y(T)$, including the permutations of the factors. This faithful domain for the image has at most $3rd\log d$ points by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action), and $r\le k$.

   Apply the diagonal part of [actions](2_linear.md#11_bounds/2_linear::lem::actions) to the **image of the current pair coset**. Lift the solution within that coset by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets), including the kernel on its subgroup. A product of two independent projected lists would lose the previous conditions.

2. **Elementary factor.** Its prime satisfies $p\le d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). Use [paired_source](#11_bounds/3_small::lem::paired_source) and [simple_quotients](../3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients). Each simple comparison is on the current restricted group of pairs. Compute the linear kernel by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). If the cocycle is nonzero on this kernel, [translation_kernel](../3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel) gives a representative and corrected stabilizer generators. Within the linear kernel keep just the kernel of the restricted cocycle.

   If the cocycle vanishes there, the affine action descends to the faithful linear image $\Lambda$, a permutation quotient in $\widehat\Gamma_d$. Evaluate the matrices and offsets on lifts of its generators.

   In this second case apply [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) **over $\Lambda$**. This choice matters. The requests are then over a group with a faithful irreducible representation of dimension $m$ at most the current prime dimension. The source is still on $2a$ points. Apply [irreducible](2_linear.md#11_bounds/2_linear::lem::irreducible) to every short request over $\Lambda$. Pull the answer back with the whole linear kernel.

   In either case, let $f(h)=w$ be the current equation before taking a simple quotient, and let $Jz$ be the lifted answer for that quotient. On $J$ solve $f(j)=(w-f(z))\bar z^{-1}$ in the remaining submodule, using the original matrices there as in [simple_quotients](../3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients). The kernel on the simple quotient can still act on this submodule. Restore $z$ on the right only after solving that equation. Finally reattach the original paired representative. The sum of all dimensions $m$ in this factor is at most $k$.

3. **Accounting.** The faithful linear images are covered by subgroups on the same two copies, using the inverse image of the linear kernel as denominator. Use elementary coordinates from [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) and recompute matrices on compressed generators. The dimension never increases.

   The number of short requests for a simple comparison is polynomial in $d+m+2$. Their lengths may be $(\mathfrak q_d N)^{O(1)}$. By [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates) this only changes the fixed powers in the degree and work estimates after substitution. The procedures inside [irreducible](2_linear.md#11_bounds/2_linear::lem::irreducible) output faithful requests directly, with no invocation of the chief series reduction. Summing the costs gives the stated bounds. $\blacksquare$

---

<a id="11_bounds/3_small::thm::small"></a>`thm::small` << [def::pair_layer](#11_bounds/3_small::def::pair_layer), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [11_bounds/2_linear::def::faithful_request](2_linear.md#11_bounds/2_linear::def::faithful_request), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle)

**Theorem (Quadratic degree in logarithmic order).**
Let $H\in\widehat\Gamma_d$ be a permutation quotient of input size $N$, and let $\ell=\lceil\log |H|\rceil$. Given the ordinary algorithm of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), internal intersection in $H$ reduces to
$$
              (d+\ell+2)^{O(1)}\ \text{faithful requests of degrees}\quad
              v\le (1+\ell)^2\mathfrak s(d,N)^{O(1)}.
$$
The local work is $2^{O(\mathsf F(d))}N^{O(1)}$. In particular if $\ell\le\mathfrak s(d,N)^{O(1)}$, the entire calculation can be completed within that time without recursive requests.

**Proof.**

Compute a chief series by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). At the first term $H$ take the direct product of the input cosets. Use [chief](#11_bounds/3_small::lem::chief) once per factor, always on the paired answer returned by the preceding test. Induction gives exactly the invariant of [pair_layer](#11_bounds/3_small::def::pair_layer). At the identity term equality has been imposed, so projection to either entry is the full intersection. For $H=1$ no tests are needed.

An empty answer is final. An implementation with a fixed schedule may still process the remaining rows. For each remaining row, substitute the singleton identity pair and discard the reply. On a perfect row charge the diagonal test. On an elementary row charge the entire affine computation, including every external comparison in its transcript. The empty-answer bit stays set. This convention preserves the per-row bound and counts every test actually made.

There are at most $\ell$ factors, each with $k\le\ell$. On every return retain only a compressed subgroup and a pair of representatives on the original two domains. Since $\ell\le 1+a\log(a+2)$, all intermediate inputs between chief factors have size polynomial in $N$. For the small-index application one may count short string calls directly. In a simple affine leaf the nonprincipal branch compares every pair of displacement rows and makes at most one further diagonal test. A bound of $2^{O(\mathsf F(d))}N^{O(1)}$ on the total number of these calls suffices here. This count concerns the expanded implementation. The polynomial bound in [chief](#11_bounds/3_small::lem::chief) counts faithful requests before they are expanded into string calls. Now [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) gives the bounds. In the special case all the faithful degrees are at most $\mathfrak s(d,N)^{O(1)}$. Use the short-domain solver in [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) with the string bound chosen in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). $\blacksquare$
