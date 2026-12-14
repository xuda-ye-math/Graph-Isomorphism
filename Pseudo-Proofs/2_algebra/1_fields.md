---
namespace: 2_algebra/1_fields
imports: []
---

# Finite fields, algebras and module isomorphism

We keep the characteristic and field degree explicit in all constructions. We use the Artin–Wedderburn theorem, Wedderburn's theorem that finite division rings are fields, and nilpotence of the Jacobson radical of a finite-dimensional algebra.

## Arithmetic and field extensions

<a id="2_algebra/1_fields::def::field_data"></a>`def::field_data`

**Definition (Field and module data).**
The coefficient field $F$ has characteristic $p$ and degree $e$ over $\mathbb F_p$. We store fields by multiplication tables in prime-field bases, or by monic irreducible polynomials and the induced power bases. Maps between fields are given on bases.

Algebras are associative with identity. We allow a multiplication table or a list of matrices generating a unital algebra over $F$. A module is given by its action matrices on the specified generators. Several modules to be compared have the same generator labels. Submodules, ideals and linear maps are given in bases. A composition series is a filtration by invariant subspaces with nonzero simple successive quotients. An isotypic component of a semisimple module is the sum of all simple submodules of one isomorphism type.

A size bound $U\ge 16$ bounds each of the following quantities.

- The prime $p$, the degree $e$, the number of specified generators and the sum of the given module dimensions over $F$.
- The matrix size for an algebra given by generators, or its dimension over $F$ for a multiplication table.
- The degree of an input polynomial or of a requested field extension. For a given tower whose fields are part of the data, the prime-field degree of its top field is at most $U$.

We count bit operations on a random-access machine. Binary powering uses the bit length of the exponent. In particular, the cost parameter includes neither the value of $p^e$ nor the value of the order of a general matrix group.

All polynomial bounds below have an absolute exponent in this measure. In particular one may try $p$ scalars or manipulate a binary exponent of size $O(e\log p)$ bits. Iterating through all $p^e$ scalars is not justified. A field of size $q$ will often occur in a Frobenius power. The power is computed by repeated squaring.

---

<a id="2_algebra/1_fields::lem::field_factors"></a>`lem::field_factors` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Lemma (Splitting products and factoring).**
In a given product of finite fields one can separate the primitive idempotents. One can factor nonzero univariate polynomials over $F$, convert between the two field encodings and construct embeddings over a given common subfield when the relative degrees divide in the required direction.

**Proof.**

1. **Idempotents.** In a product of $s$ fields the fixed space of the $p$-power map is $\mathbb F_p^s$. Compute it by linear equations in a prime-field basis. If its dimension exceeds one, choose a fixed element $a$ outside the prime-field multiples of the identity. For $c\in\mathbb F_p$ compute

   $$
                          1-(a-c)^{p-1}.
   $$

   These elements are orthogonal idempotents. The nonzero ones split the product into at least two smaller products. Repeat in each piece using its own identity.

2. **Polynomial factors.** Set aside the leading coefficient. A nonzero constant needs no factors. For a monic input $f$ of degree $n>0$ work in $A=F[X]/(f)$. For each prime-field basis element $w$ of $A$, each $0\le k<en$ and each $c\in\mathbb F_p$, test the gcd of $f$ with a representative of

   $$
       T_k(w)-c,\qquad T_k(w)=\sum_{j=0}^{k-1}w^{p^j}.
   $$

   Split at the first gcd of degree strictly between $0$ and $n$ and recurse on the divisor and quotient. This retains multiplicities.

   To prove completeness, suppose $f$ has a proper irreducible factor $g$. Let $\pi:A\to D=F[X]/(g)$ and take $k=e\deg g$, which lies in the tested range. Modulo $g$, the sum $T_k(w)$ is the absolute trace of $\pi(w)$. For $c$ equal to this trace the gcd contains $g$, so its degree is positive. If all splitting tests fail, the gcd must be all of $f$. Thus $T_k(w)$ equals that scalar already in $A$. Both maps are prime-field linear, giving

   $$
                   T_k(w)=\operatorname{Tr}_{D/\mathbb F_p}(\pi(w))\,1_A
                   \qquad(w\in A).
   $$

   Choose $0\ne z\in\ker\pi$. Then $T_k(z)=0$, so $z^{p^k}-z=T_k(z)^p-T_k(z)=0$. Put $u=z^{p^k-1}$. We have $zu=z$, and multiplying this identity by $z^{p^k-2}$ gives $u^2=u$. Thus $u$ is a nonzero idempotent in $\ker\pi$.

   Lift an element of $D$ of absolute trace one to $x\in A$, using surjectivity of the trace for finite fields. The displayed formula gives $T_k(ux)=0$ since $ux$ is in the kernel. But $u^{p^j}=u$ gives $T_k(ux)=uT_k(x)=u$, a contradiction. This proof never assumed that $f$ was square-free.

3. **Field generators and embeddings.** For a finite extension $L/K$ of degree $m>1$, put $q=|K|$. For each exact prime power $r^j$ in $m$ choose an element fixed by the $q^{r^j}$-power map and moved by the $q^{r^{j-1}}$-power map. The required fixed spaces are available by linear equations, and their dimensions over $K$ are $r^j$ and $r^{j-1}$.

   The sum of the chosen elements has degree $m$. Indeed the $q^{m/r}$-power map moves exactly the term for $r$ in this sum, so the sum belongs to no maximal proper intermediate field. This gives a power basis, with the case $m=1$ immediate. Factoring the generator's minimal polynomial in the target field supplies an embedding whenever the degree condition holds. $\blacksquare$

---

<a id="2_algebra/1_fields::lem::field_extension"></a>`lem::field_extension` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Lemma (Constructing extensions).**
One can construct a field extension of any prescribed positive degree $m$ over $F$. All intermediate fields and polynomial quotient algebras used for this construction have dimension at most $e m^2$ over the prime field.

**Proof.**

1. **Prime degrees.** Factor $m$ by trial division and proceed one prime degree $r$ at a time. Let $K$ be the current field. Its prime-field degree is at most $em/r$.

2. **Characteristic prime.** If $r=p$, choose $a\in K$ of nonzero trace to $\mathbb F_p$ by testing a basis. Such an element exists by separability. For any root $\alpha$ of $X^p-X-a$ one has

   $$
                \alpha^{|K|}-\alpha
                    =\operatorname{Tr}_{K/\mathbb F_p}(a).
   $$

   Indeed summing the successive $p$-power images of $\alpha^p-\alpha=a$ telescopes. The $|K|$-power map translates $\alpha$ by the displayed nonzero element of $\mathbb F_p$. Its iterates first return after $p$ applications. Thus the minimal polynomial of $\alpha$ has degree $p$, and the given polynomial supplies the extension.

3. **Other primes.** Suppose $r\ne p$. Adjoin a nonidentity $r$-th root of unity by factoring $X^r-1$ via [field_factors](#2_algebra/1_fields::lem::field_factors). This gives a field $D$ of degree at most $r-1$ over $K$. Starting with that root, take successive $r$-th roots in $D$ by factoring until no root exists. Each successful step increases the order by a factor of $r$.

   For the last element $a$, take a root $\alpha$ of $X^r-a$. The $|D|$-power map takes it to $\zeta\alpha$ for some $r$-th root of unity $\zeta\in D$. Since $\alpha\notin D$, the multiplier is nonidentity and the orbit has size $r$.

   Consequently $D[X]/(X^r-a)$ is a field of degree $r[D:K]$ over $K$. Take the fixed field of the $|K|^r$-power map by linear equations. It has degree $r$ over $K$. Store this field by its multiplication table before proceeding. Every temporary polynomial quotient over $D$ has relative degree at most $r$, which proves the dimension bound. $\blacksquare$

---

<a id="2_algebra/1_fields::lem::norm_preimage"></a>`lem::norm_preimage` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Lemma (Norm preimage).**
Given $L/D$ of degree $m$ and $v\in D^\times$, one can construct $z\in L^\times$ of norm $v$. The only prime divisors of the multiplicative group orders needed by the algorithm are those dividing $m$.

**Proof.**

1. **Relevant primes.** Put $q=|D|$. From the prime factors of $m$ obtain by trial division the full prime powers $r^b$ dividing $q-1$ for which $r\mid m$. The remaining divisor $s$ is coprime to $m$.

2. **Primary components.** By the Chinese remainder theorem decompose $v$ into its primary components for these $r$ and a component of order dividing $s$. The latter is the norm of its $m$-th root in $D^\times$ obtained by inverting $m$ modulo $s$. Omit this component when $s=1$.

   Explicitly, for each coprime factor $b_0$ in the decomposition of $q-1$, use an integer exponent congruent to one modulo $b_0$ and zero modulo $(q-1)/b_0$. The corresponding powers of $v$ multiply to $v$. If $w$ is the component of order dividing $s$ and $mi\equiv1\bmod s$, then $N_{L/D}(w^i)=w^{mi}=w$ because $w$ lies in the base field.

3. **Root extraction.** Now fix $r\mid\gcd(m,q-1)$. Determine the exact $r$-part $r^a$ of $q^m-1$. Find an element of order $r$ in $L$ by factoring $X^r-1$ as in [field_factors](#2_algebra/1_fields::lem::field_factors). Take successive $r$-th roots until its order becomes $r^a$. In a cyclic group every element of $r$-power order below $r^a$ lies in the image of the $r$-th power map on the $r$-primary subgroup. Each successful extraction raises the order by a factor $r$.

   The norm is the power $(q^m-1)/(q-1)$. This exponent has $r$-part $r^{a-b}$, so the resulting element has norm $h$ of order $r^b$. Every requested $r$-component belongs to $\langle h\rangle$.

   If the desired component is $h^j$, the digit $j\bmod r$ is determined by raising this component to $r^{b-1}$ and matching among $r$ possible powers of $h^{r^{b-1}}$. Divide out the recovered power of $h$ and repeat in the subgroup generated by $h^r$. Raising the chosen lift of $h$ to the recovered exponent gives the required component of the preimage. Multiply the preimages to finish. $\blacksquare$

---

## Radicals and matrix blocks

<a id="2_algebra/1_fields::lem::radical"></a>`lem::radical` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Lemma (Recovering the Jacobson radical).**
One can find the Jacobson radical of a finite-dimensional $F$-algebra $A$ from determinants over the prime field and linear equations.

**Proof.**

1. **Determinant tests.** Work over the prime field. This leaves the underlying ring and its radical unchanged. Write $N=\dim_{\mathbb F_p} A$, let $L_z$ denote left multiplication by $z$, and put $D_z(t)=\det(1+tL_z)$. Begin with $I_0=A$. For $1\le j\le N$ put

   $$
     I_j=\{x\in I_{j-1}:[t^j]D_{yx}(t)=0\text{ for every }y\in A\}.
   $$

   We show inductively that $I_j$ is a left ideal and that the tests are linear in both arguments on $A\times I_{j-1}$.

   The tests must be taken in this order. In positive characteristic a trace test alone can vanish on a whole matrix block, and the higher determinant coefficients on all of $A$ need not be additive. We prove additivity of each new coefficient on the space left by the preceding ones.

2. **Additivity of the next coefficient.** Put $I=I_{j-1}$. The earlier tests with $y=1$ give $D_z(t)\equiv 1\bmod t^j$ for all $z\in I$. For $u,v\in I$ start with $P=1+t(u+v)$ and match $Q=(1+tu)(1+tv)$ in $A[t]$ through degree $j$.

   For $k=2,\ldots,j$ multiply $P$ on the right by $1+t^k z_k$ with $z_k=[t^k]\,(Q-P)$. Since $P$ has constant term one, this corrects coefficient $k$ without changing lower coefficients. All positive-degree coefficients stay in $I$ by left ideal closure, so $z_k\in I$.

   Apply the left regular representation to the coefficients and take determinants modulo $t^{j+1}$. Each correction factor has determinant $D_{z_k}(t^k)\equiv 1\bmod t^{j+1}$ because $kj\ge j+1$. Thus

   $$
      D_{u+v}(t)\equiv D_u(t)D_v(t)\pmod{t^{j+1}}.
   $$

   The degree-$j$ coefficient on the right is the sum of the two degree-$j$ coefficients. This proves additivity and hence linearity over $\mathbb F_p$.

3. **Linear equations.** For $x\in I$ and $y\in A$ we have $yx\in I$. Hence $(y,x)\mapsto [t^j]D_{yx}(t)$ is bilinear. Test $y$ on one fixed basis of $A$ and solve the resulting equations on a basis of $I$. The kernel is closed under left multiplication by $a\in A$ because $y(ax)=(ya)x$. This completes the induction.

4. **Termination.** Since $\deg D_z\le N$, membership in $I_N$ means $D_{yx}=1$ for every $y\in A$. If $x$ is in the Jacobson radical then each $yx$ is nilpotent, so $1+tL_{yx}$ has a polynomial inverse. Its determinant is a unit of $\mathbb F_p[t]$ with constant term one, hence equals one.

   Conversely $D_{yx}(1)=1$ makes $L_{1+yx}$ bijective. The preimage of $1$ is a right inverse of $1+yx$, and injectivity then makes it a two-sided inverse. Thus $1+yx$ is a unit for every $y$. If a maximal left ideal $M$ omitted $x$, we would have $M+Ax=A$, so $1+yx\in M$ for some $y$, impossible for a unit. Hence $x$ belongs to every maximal left ideal and thus to the radical. Convert the resulting space to an $F$-basis. $\blacksquare$

---

<a id="2_algebra/1_fields::lem::nonunit"></a>`lem::nonunit` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Lemma (A nonzero nonunit).**
In any nonzero finite-dimensional algebra $B$ over $F$ one can either certify that $B$ is a field or find a nonzero nonunit.

**Proof.**

1. **Commuting elements.** Start with $W=0$ over $\mathbb F_p$. While $C_B(W)>W$, append a vector of a basis of the centralizer outside $W$. The enlarged span is still commutative. After at most $\dim_{\mathbb F_p} B$ enlargements we have $W=C_B(W)$. As a centralizer, $W$ is then a unital subalgebra.

2. **Testing the subalgebra.** A nonzero vector in the kernel of $a\mapsto a^p$ on $W$ is a nonunit in $B$. Otherwise $W$ is reduced, since iterates of this injective map kill all nilpotents. Thus $W$ is a product of fields. Apply [field_factors](#2_algebra/1_fields::lem::field_factors). A proper nonzero idempotent is a nonunit in $B$. We are left with a field $L=W$, and finish if $L=B$.

3. **Frobenius equations.** Let $h=[L:\mathbb F_p]$ and $\sigma(a)=a^p$. Use linear equations over $\mathbb F_p$ to form

   $$
     B_i=\{y\in B:ya=\sigma^i(a)y\text{ for all }a\in L\},
                 \qquad 0\le i<h .
   $$

   Right multiplication by a field generator of $L$ on the left $L$-space $B$ is annihilated by its separable minimal polynomial over $\mathbb F_p$. The polynomial splits over $L$ with roots the Frobenius conjugates of the generator. Hence $B$ is the direct sum of these eigenspaces $B_i$. Since $B_0=L<B$, choose the smallest positive $i$ with $B_i\ne0$ and take $0\ne y\in B_i$. Test invertibility by linear equations, returning $y$ if singular.

4. **Norm correction.** Products of elements in $B_i,B_j$ lie in $B_{i+j}$ with indices modulo $h$, and inversion of a unit negates the index. Thus $i\mid h$, since otherwise $y^{-\lfloor h/i\rfloor}$ has nonzero index $h\bmod i<i$. Write $m=h/i>1$. We have $y^m\in L^\times$, fixed by $\sigma^i$ since it commutes with $y$.

   Compute the fixed field $D=L^{\langle\sigma^i\rangle}$ by linear equations. It satisfies $[L:D]=m$. By [norm_preimage](#2_algebra/1_fields::lem::norm_preimage) take $z\in L^\times$ of norm $y^{-m}$ to $D$. The relation $yz=\sigma^i(z)y$ gives, for $g=zy$,

   $$
              g^m=\left(\prod_{b=0}^{m-1}\sigma^{bi}(z)\right)y^m
                  =N_{L/D}(z)y^m=1.
   $$

   The powers $1,g,\ldots,g^{m-1}$ are units in distinct summands $B_{bi}$, so their sum is nonzero. This sum annihilates $1-g$, which is itself nonzero since $g\in B_i$ and $1\in B_0$. Return $1-g$. $\blacksquare$

---

<a id="2_algebra/1_fields::prop::module_factors"></a>`prop::module_factors` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Proposition (Decompositions).**
One can construct the following data.

1. A composition series of a module over its given coefficient field, and the isotypic components in a semisimple module.
2. A matrix realization of each simple block in the semisimple quotient of an algebra, over the center of that block.
3. A direct sum decomposition of a module into indecomposable summands.

**Proof.**

1. **Composition series.**
   Use left modules in this construction. A right module becomes a left module over the opposite algebra, with exactly the same invariant subspaces and module maps. Form the matrix algebra $A$ generated by the action matrices and $F$-scalars. Start with the identity and close the span by multiplication by the generators. Each strict enlargement increases dimension. For a nonzero module $V$, if $J=J(A)$ computed by [radical](#2_algebra/1_fields::lem::radical) is nonzero, the subspace $JV$ is nonzero by faithfulness for the image algebra. It is proper by nilpotence. Recurse on this submodule and the quotient.

   Otherwise $A$ is semisimple. Write $V$ abstractly as a sum of simple types with multiplicities $m_i$. Its endomorphism algebra is a product of matrix rings of sizes $m_i$ over the finite endomorphism fields of the simple types. Hence it is a field exactly when $V$ consists of a single simple copy. We can test this without knowing the summands. Compute the commuting matrices by linear equations and apply [nonunit](#2_algebra/1_fields::lem::nonunit).

   A nonzero nonunit in the endomorphism algebra has a nonzero proper invariant kernel, since an invertible intertwiner has an intertwining inverse. Recurse on that kernel and its quotient. Lift the quotient series by taking inverse images above the kernel series. For $V\ne0$ there are at most $2\dim_F V-1$ nodes since each split divides the dimension additively. The zero module has the empty series.

   If the module is semisimple then the radical of $A$ annihilates it, so the image algebra is semisimple. The primitive idempotents in its center given by [field_factors](#2_algebra/1_fields::lem::field_factors) project onto the isotypic components.

2. **Matrix blocks.**
   Pass to the quotient by the radical and split its center as before. In a simple block $B$ that is not a field, use [nonunit](#2_algebra/1_fields::lem::nonunit) to find $x\ne 0$ singular. Solve $xyx=x$ linearly for $y$. Existence follows on the abstract natural module by taking a right inverse on the image of $x$ and extending linearly. Then $a=xy$ is a proper nonzero idempotent. Continue in the corners $aBa$ and $(1-a)B(1-a)$, both full matrix algebras over the same center. The two natural dimensions add to the original natural dimension.

   The final corner identities are a complete system of orthogonal primitive idempotents. For any one of them, say $f$, the left ideal $Bf$ is a natural module since $f$ has rank one. Represent left multiplication on $Bf$ in a basis over the center. This gives the required isomorphism onto a full matrix algebra.

3. **Indecomposable summands.**
   In the endomorphism algebra $B$ of the module, find the primitive idempotents of $B/J(B)$ from the splitting in the previous step. Lift one such idempotent arbitrarily to $x\in B$. Since $x^2-x$ is in the radical, a power $a=x^{p^j}$ with $p^j\ge\dim_F B$ is idempotent. This uses the nilpotence bound $J(B)^{\dim_F B}=0$, which follows from strict descent of its nonzero powers. The new idempotent has the required residue. Repeat in $(1-a)B(1-a)$ to obtain orthogonal lifts. This corner maps onto the corresponding quotient corner with nilpotent kernel and semisimple image, so that kernel is its radical.

   A lift cannot split into two nonzero orthogonal idempotents, as an idempotent in a nilpotent ideal vanishes. The lifts sum to the identity for the same reason applied to their complement. Their images split the module into indecomposable summands, since any further direct splitting would split the corresponding projection in $B$. $\blacksquare$

---

## Witnesses and bit complexity

<a id="2_algebra/1_fields::lem::module_isomorphism"></a>`lem::module_isomorphism` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Lemma (Module isomorphism by cutting idempotents).**
One can decide whether two given modules $V,W$ are isomorphic and construct an isomorphism when one exists.

**Proof.**

1. **Projections.** Form the algebra $A$ of endomorphisms of $V\oplus W$ commuting with the given actions. In $A$ let $e,f=1-e$ denote the two projections. An isomorphism extends to an invertible map exchanging the two summands, and conversely such a map restricts to an isomorphism. Hence it suffices to conjugate $e$ to $f$ by a unit. The case $V=W=0$ is immediate.

2. **Semisimple quotient.** Pass to $B=A/J(A)$ by [radical](#2_algebra/1_fields::lem::radical), and initialize $i,j$ to the residues of $e,f$. They are orthogonal idempotents. While there exists $0\ne x\in jBi$, solve $xyx=x$ linearly for $y\in iBj$. Such a solution exists because the left ideal $Bx$ is a summand of the semisimple left regular module. Its projection is right multiplication by an idempotent $e_x\in Bx$ with $xe_x=x$. Write $e_x=zx$ and take $y=izj$. Replacing $y$ by $yxy$ preserves the equation and gives $yxy=y$. Thus

   $$
      i_0=yx,\qquad j_0=xy,\qquad
      i_0^2=i_0,\qquad j_0^2=j_0.
   $$

   Replace $i,j$ by $i-i_0,j-j_0$. Each step strictly decreases the dimension of $iB$. Continue until $jBi=0$. Denote the cumulative sums of the partial inverses by $X=\sum x$ and $Y=\sum y$, using the same letters $e,f$ for the original residues. By orthogonality, $i=e-YX$, $j=f-XY$, $iY=Yj=0$.

   For example $x=j_0xi_0$ and $y=i_0yj_0$ by the two partial inverse identities. All later choices have their left and right supports in the complementary idempotents. This kills every cross term between different cuts. The nonzero summand $i_0 B$ is removed from $iB$, so there are at most $\dim_F B$ cuts.

3. **Rejection.** Suppose a unit $u$ satisfies $ue=fu$. For $w\in eBi$ we have $juw=0$ since $uw\in fBi$. Thus $XYuw=uw$. The self-map $w\mapsto Yuw$ of $eBi$ is injective and hence surjective by finiteness. Left multiplication by $i$ kills its image, so $i=i^2=0$.

   For $w\in jBf$ we have $wui=0$ and $wuYX=wu$. The self-map $w\mapsto wuY$ of $jBf$ is again injective and surjective. Right multiplication by $j$ kills its image, giving $j=j^2=0$. Thus either nonzero residual excludes conjugacy.

4. **Lifting a unit.** When both residual projections vanish, add the elements $x+y$ from all the steps. Their supports are pairwise orthogonal, each square is $i_0+j_0$ for its step, and those squares sum to the identity. The sum is an involutory unit in $B$ conjugating the original images of $e,f$. Lift it arbitrarily to $u\in A$. Then

   $$
                           f u e+(1-f)u(1-e)
   $$

   has the same residue, since the residue of $u$ already interchanges the two projections. Any lift of a unit modulo the radical is a unit. To see this, lift an inverse as well. Both products differ from one by nilpotent elements and have inverses given by finite geometric sums. The displayed map $v$ furthermore satisfies $ve=fv=fue$ exactly. Its restriction takes the image of $e$ bijectively onto the image of $f$, giving the required module isomorphism. $\blacksquare$

---

<a id="2_algebra/1_fields::thm::field_cost"></a>`thm::field_cost` << [def::field_data](#2_algebra/1_fields::def::field_data)

**Theorem (Polynomial cost of the algebra algorithms).**
Each of the following tasks takes $U^{O(1)}$ deterministic bit operations in the stated model.

- Field arithmetic, factoring a nonzero univariate polynomial, constructing an extension, computing an embedding or finding a norm preimage.
- Forming an action algebra, computing its radical and the matrix blocks of the semisimple quotient, solving intertwining equations, and computing a composition series, an indecomposable decomposition or the isotypic components in a semisimple restriction.
- Testing module isomorphism with a witness.

The same bound applies to computing the endomorphism field of a simple module and rewriting that module as an absolutely simple module over this field.

**Proof.**

1. **Dimensions and arithmetic.** All tables have polynomial dimension over the prime field. Indeed the action and endomorphism algebras on an $n$-dimensional module have prime-field dimension at most $en^2$. Corners and quotients never increase the algebra dimension. Inside a simple block a matrix realization uses a minimal ideal by [module_factors](#2_algebra/1_fields::prop::module_factors). The computation of [nonunit](#2_algebra/1_fields::lem::nonunit) uses at most $\dim_{\mathbb F_p} B$ centralizer enlargements and at most that many Frobenius systems, followed by at most one norm preimage in a subfield of $B$.

   Arithmetic in these bases, linear systems and polynomial determinants have polynomial bit cost. For example, compute $\det(1+tM)$ by fraction-free elimination. The leading principal minors have constant term one. Successive Schur complements with exact division by the preceding pivot leave minors of degree at most the matrix size. For [radical](#2_algebra/1_fields::lem::radical), each of the $N$ stages uses at most $N^2$ such determinants of size $N$ to form the coefficient matrix, followed by linear elimination over the prime field.

2. **Field constructions.** The splitting in [field_factors](#2_algebra/1_fields::lem::field_factors) uses at most the input dimension many final components. A degree-$n$ polynomial needs at most $p(en)^2$ gcd tests at one node. Compute $T_{k+1}(w)=w+T_k(w)^p$ modulo the current polynomial by binary powering. Every split divides the degree additively, so a positive-degree input has at most $2n-1$ nodes.

   In [field_extension](#2_algebra/1_fields::lem::field_extension) and [norm_preimage](#2_algebra/1_fields::lem::norm_preimage) the relevant prime divisors come from explicit extension degrees. Powering uses the bit lengths of field orders, and the number of successive root extractions is bounded by those lengths. The prime-field searches are polynomial because $p$ is charged by value.

3. **Module operations.** Generating an algebra by successive span enlargements, lifting idempotents and the cuts in [module_isomorphism](#2_algebra/1_fields::lem::module_isomorphism) each require polynomially many linear calculations at the current dimension. Composition and matrix-block splits divide the relevant dimension additively, giving trees of polynomial size. For a simple module its endomorphism algebra $E$ is a finite division ring and hence a field. The image algebra is the full algebra of $E$-linear maps by the simple block description. An $E$-basis therefore gives the required absolutely simple module. $\blacksquare$
