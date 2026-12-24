---
namespace: 7_vectors/2_alternating
imports:
  - ../2_groups/1_presentations.md
  - ../5_positions/3_batches.md
---

# Quotients of alternating representations

For an alternating group on many letters we need a family of small quotients of a projective module. The construction uses a dual line fixed projectively by an alternating group on the discarded letters. Both the label count and the number of retained letters will be controlled by the dimension.

The first proof works directly with projective matrices in all characteristics. It has two separate tasks. Over an algebraic closure we prove that a suitable line exists. Over the input field we find one by linear equations, without enumerating weights or constructing an extension. The last part of this module gives an independent verification using the tabloid form.

## A small retained set

<a id="7_vectors/2_alternating::prop::short"></a>`prop::short` << [5_positions/3_batches::def::projective](../5_positions/3_batches.md#5_positions/3_batches::def::projective)

**Proposition (Invariant line with few retained letters).**
Let $X$ be an absolutely simple projective $A_j$-module over a finite field, with $j\ge7$ and $h=\dim X\ge2$. One can compute an integer $u$ and a line of $X^*$ invariant under the alternating group on the complement of a prescribed $u$-set, with
$$
      0\le u\le j,\qquad
      u=j\ \text{or}\ j-u\ge5,\qquad
      u+\log\binom{j}{u}\le32\log h .
$$
The search takes polynomially many group and linear operations in the generator data and $j$.

**Proof.**

1. **Choose commuting tests.** For $j<15$ take $u=j$. The cost is at most $14\log h$. Otherwise put $k=\lfloor j/5\rfloor\ge3$. Use $k$ disjoint ordered blocks of five letters, leaving fewer than five extra letters. Calculations until the final search are on the dual over the algebraic closure.

   In each block choose the same cycle $\sigma_i$ of odd prime order $\ell$ distinct from the characteristic, and the same involution $\tau_i$ inverting it. For characteristic different from five take $(1\,2\,3\,4\,5)$ and $(2\,5)(3\,4)$. In characteristic five take $(1\,2\,3)$ and $(2\,3)(4\,5)$. Both choices are inside the alternating group of the block.

   Lifts on disjoint blocks commute as matrices. Indeed their commutator is scalar because the underlying permutations commute. Fixing one lift gives a well-defined multiplicative character on the alternating group of the other block, since scalar commutators multiply and rescaling a lift has no effect. This character is trivial by perfectness of $A_5$. The same argument works for a block and any element supported off it.

2. **Remove scalar ambiguity.** For one block let $U,R$ represent $\sigma_i,\tau_i$. For nonzero scalars $c,q$ we have

   $$
       U^\ell=cI,\qquad R^{-1}UR=qU^{-1},\qquad q^\ell=c^2 .
   $$

   The last equality follows by raising the middle identity to the $\ell$-th power. Set $z=q^{(\ell-1)/2}/c$. Then $z^2 q=1$ and $z^\ell c=1$. Thus $X_i=zU$ satisfies

   $$
       X_i^\ell=I,\qquad R^{-1}X_iR=X_i^{-1}.
   $$

   This lift is unique. A further multiplier would have square and $\ell$-th power both one. Changing the scalar of $R$ does not change either identity. Consequently every even permutation of the ordered blocks carries the $X_i$ to the corresponding $X_{i'}$ by conjugation, with no residual scalar. This normalization is needed because we will count eigenvalues equal to one.

3. **Count the active blocks.** The $X_i$ commute and are diagonalizable, since $x^\ell-1$ has no repeated roots. Split the dual into simultaneous eigenspaces. Call the list of their eigenvalues a weight and its nonidentity entries its support. Choose a weight of maximal support size $a$ among the nonzero spaces.

   The even block permutations are transitive on all $a$-subsets. Indeed an odd choice of transporter can be corrected by a transposition inside the target subset or its complement, since $k\ge3$. Independently, each $\tau_i$ in an active block inverts precisely that eigenvalue. It changes the weight since a nonidentity root of odd order differs from its inverse. Distinct weights have disjoint summands, each of positive dimension. Therefore

   $$
                         h\ge 2^a\binom{k}{a}.
   $$

4. **Discard the unused letters.** If $a=k$, take $u=j$. Then $j\le5a+4\le9\log h$. Suppose $a<k$. Retain the union $B$ of the $a$ active blocks and put $u=5a$. Let $W$ be the common eigenspace obtained by prescribing the chosen eigenvalues **only on the active blocks**. It is nonzero and stable under the alternating group of the complement by step 1.

   Every unused $X_i$ acts as the identity on $W$. Indeed the simultaneous decomposition of $W$ could otherwise be refined to exhibit a weight with more than $a$ active blocks. The projective action on $W$ of the complementary alternating group therefore has a nonidentity cycle in its kernel. At least five letters remain. Simplicity makes the whole complementary group act by scalars on $W$. Every line of $W$ is consequently invariant. This assertion concerns the restriction to $W$.

   If $a=0$ the same argument gives an invariant line under $A_j$ itself, impossible by absolute simplicity and $h\ge2$. For $1\le a<k$, use $j<5(k+1)\le10k$ and $\binom{k}{a}\ge(k/a)^a$. With $\mathrm e$ the base of the natural logarithm,

   $$
     \begin{aligned}
       u+\log\binom{j}{u}
         &\le 5a\bigl(1+\log(\mathrm e j/(5a))\bigr)\\
         &\le 5a(1+\log(2\mathrm e))+5\log\binom{k}{a}\\
         &\le 18\bigl(a+\log\binom{k}{a}\bigr)\le18\log h .
     \end{aligned}
   $$

   The binomial lower bound follows by comparing each $(k-i)/(a-i)$ with $k/a$. For the upper bound use $u!\ge(u/\mathrm e)^u$. The common allowance $32\log h$ covers all branches. Transitivity of $A_j$ on subsets of fixed size lets us prescribe the retained set.

5. **Find the line over the given field.** Try every $u$ with empty complement or at least five complementary letters. For the latter case take all three-cycles $s$ on the complement. For each, a transposition in its support times a transposition on two further complementary letters is an even permutation $t$ inverting $s$. Hence $[s,t]=s^{-1}t^{-1}st=s$.

   Use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) to express $s,t$ by the supplied generators and evaluate their dual lifts. Their matrix commutator is a lift of $s$ independent of both scalars. On any invariant line the two lifts act by scalars, so this commutator fixes the line pointwise. Conversely a nonzero vector fixed by all the commutators spans an invariant line, since the three-cycles generate.

   Stack the linear fixed-vector equations over the given field. Matrix rank does not change on extending scalars. Thus an invariant line over the algebraic closure forces a nonzero solution over the given field. With empty complement simply choose any line. Among successful tests minimize the integer $2^u\binom{j}{u}$. This compares the costs exactly, and there are at most $j+1$ tests of at most $j^3$ cycles each. $\blacksquare$

---

<a id="7_vectors/2_alternating::cor::quotients"></a>`cor::quotients` << [5_positions/3_batches::def::projective](../5_positions/3_batches.md#5_positions/3_batches::def::projective)

**Corollary (Equivariant family of quotient maps).**
Suppose the action of the proposition extends projectively to $A_j\le J\le S_j$. With the same choice of $u$ there are surjections $\pi_B:X\to W_B$, indexed by all $u$-subsets, whose joint map into $\bigoplus_B W_B$ is injective. The kernels are transported by $J$. The projective action of $J_B$ on $W_B$ factors through its permutations on $B$ and at most one sign on the complement. All maps are obtainable by linear algebra on at most $h^{32}$ labels.

**Proof.**

1. **The full solution space.** Let $K_B$ be the alternating group on the complement of $B$. For every three-cycle $s$ in $K_B$ take a dual commutator lift $C_s$ as in [short](#7_vectors/2_alternating::prop::short). Keep the space
   $$
                W_B^*=\{\lambda\in X^*:\lambda C_s=\lambda
                                \text{ for every such }s\}.
   $$
   This is $X^*$ for an empty complement. Otherwise it is nonzero, and a nonzero $\lambda$ belongs to it exactly when its line is $K_B$-invariant. Indeed the two lifts in each commutator act by scalars on every such line, and the three-cycles generate $K_B$. This description is independent of all choices of inverters and lifts. Since $g^{-1}K_Bg=K_{B^g}$, every lift of $g\in J$ takes $W_B^*$ to $W_{B^g}^*$ on the dual.

2. **Evaluation.** The sum of the $W_B^*$ is a nonzero invariant subspace of the simple dual and hence equals $X^*$. Evaluation $X\to (W_B^*)^*=W_B$ is surjective since a functional on a subspace extends to the whole space. The kernels are the corresponding annihilators, so they move with $B$ and have zero intersection.

   The joint kernel of restriction to $B$ and the complementary sign in $J_B$ is $K_B$. Each $C_s$ fixes the entire solution space pointwise. Thus $K_B$ acts projectively trivially on $W_B$. Rescaling a lift on $X$ by $c$ multiplies every induced quotient map by $c$. By [short](#7_vectors/2_alternating::prop::short) there are at most $h^{32}$ linear systems, each of polynomial size. $\blacksquare$

---

## Independent verification using partitions

The preceding construction is complete. We give a second derivation of the size estimate to separate two questions that often arise for alternating groups. A projective representation may fail to lift to a linear one. Even after it lifts, a dimension estimate for the symmetric group requires an additional passage from the alternating group. We handle the two questions separately.

<a id="7_vectors/2_alternating::def::specht"></a>`def::specht`

**Definition (Partitions and the tabloid form).**
Work over an algebraic closure of a field of prime characteristic $p$. A partition $\lambda$ of $j$ is a weakly decreasing list of positive row lengths summing to $j$. It is $p$-regular if no positive length occurs $p$ or more times. A tableau fills its rows with the $j$ letters exactly once. Its tabloid remembers the unordered set in each row, with the rows kept in order.

In the permutation space $M^\lambda$ take the tabloids as an orthonormal basis for a symmetric bilinear form. If $C_t$ independently permutes entries in each column of a tableau $t$, put

$$
 \kappa_t=\sum_{\pi\in C_t}\operatorname{sgn}(\pi)\pi,\qquad
 e_t=\{t\}\kappa_t,\qquad
 S^\lambda=\langle e_t:t\text{ has shape }\lambda\rangle,\qquad
 D^\lambda=S^\lambda/(S^\lambda\cap (S^\lambda)^\perp).
$$

Here $\{t\}$ is the tabloid of $t$, and $e_t$ is its polytabloid. We use the conventions of [Law](../references.md#references::ref::Law). The radical in this formula belongs to the restricted bilinear form. The proof below includes the nonvanishing assertion that will be needed after deleting a row.

---

<a id="7_vectors/2_alternating::lem::classification"></a>`lem::classification` << [def::specht](#7_vectors/2_alternating::def::specht)

**Lemma (The simple modules in the tabloid convention).**
Over an algebraically closed field of characteristic $p>0$, the modules $D^\lambda$ for $p$-regular partitions of $j$ are nonzero and give exactly the simple $S_j$-modules, without repetition.

**Proof.**

1. **Column alternation.** Let $t$ have shape $\lambda$. If two letters of one column of $t$ are in the same row of a tabloid $R$, then $R\kappa_t=0$. Pair the terms using the transposition of these letters. The cancellation works also in characteristic two.

   Suppose $R$ has shape $\mu$ and survives this test. Its first $a$ rows use at most $\min(a,b)$ letters from a column of height $b$. Summing over columns gives

   $$
        \sum_{i\le a}\mu_i\le \sum_{i\le a}\lambda_i
        \quad\text{for every }a .
   $$

   For $\mu=\lambda$ all these inequalities are equalities, separately in each column. Row $i$ then contains one letter from every column of height at least $i$. Hence $R=\{t\}\pi$ for a unique $\pi\in C_t$. Its contribution is $\operatorname{sgn}(\pi)e_t$. By linearity,

   $$
                    v\kappa_t=\langle v,e_t\rangle e_t
                    \qquad (v\in M^\lambda).
   $$

   A submodule of $S^\lambda$ containing a vector outside the radical thus contains some $e_t$, and hence all its translates. This proves simplicity whenever the quotient is nonzero.

2. **A nonzero pairing.** Write $m_b$ for the number of rows of length $b$. Let $u$ be obtained from $t$ by reversing the entries of every row. We claim that

   $$
                        \langle e_t,e_u\rangle=\prod_{b\ge1}(m_b!)^b .
   $$

   To count a common tabloid, attach to each letter its column numbers $c,c'$ in $t,u$. Their sum is one more than the original row length. If the maximal length is $b$, a row of length $b$ in the common tabloid uses each of $1,\ldots,b$ exactly once for each column number. Thus the sum of $c+c'$ over its letters is $b(b+1)$. Every letter contributes at most $b+1$, so each comes from an original row of length $b$.

   Removing all rows of this length repeats the argument for the next length. Within the rows of length $b$, choose a permutation of those $m_b$ rows independently in each of the $b$ columns of $t$. This describes every common tabloid exactly once. For $u$ the same permutations occur in reverse column order, so the two signs multiply to one. The displayed integer is nonzero in the field when every $m_b<p$. In particular, both polytabloids have nonzero images in $D^\lambda$.

3. **Distinct labels.** For such a $\lambda$, the operator $\kappa_t$ acts nontrivially on $D^\lambda$ by the preceding two steps, applied to $e_u$. If $D^\lambda\simeq D^\mu$, this operator cannot vanish on $M^\mu$, which has $D^\mu$ as a subquotient. Step 1 gives the partial-sum inequalities. Interchanging $\lambda,\mu$ gives the reverse inequalities, so the partitions coincide.

4. **Exhaustion.** The traces of the distinct simple modules are linearly independent as functions on $S_j$. Indeed the quotient of its group algebra by the Jacobson radical is a product of full matrix algebras over the algebraically closed field. A lift of one diagonal matrix unit in one factor has trace one there and zero in every other simple module. A relation on group elements would extend by linearity to those lifts.

   For each permutation $g$, separate its commuting $p$-part and prime-to-$p$ part by taking powers in $\langle g\rangle$. The latter acts diagonally after a basis change. On each of its eigenspaces the $p$-part is unipotent, so deleting that part preserves the trace. The number of simple modules is therefore at most the number of conjugacy classes of permutations of order prime to $p$.

   Their cycle partitions use lengths $b$ prime to $p$. Expand the multiplicity of each such length in base $p$. A digit $a$ at place $e$ gives $a$ parts of size $bp^e$. This is a weight-preserving bijection to $p$-regular partitions, with inverse obtained by removing the powers of $p$ from all lengths. The modules in steps 2 and 3 attain the upper bound. $\blacksquare$

---

<a id="7_vectors/2_alternating::lem::gram"></a>`lem::gram` << [def::specht](#7_vectors/2_alternating::def::specht)

**Lemma (Changing the first row).**
Suppose $\lambda=(j-r,\nu)$ is $p$-regular, $r\ge1$ and $j\ge3r$. Then
$$
                 \dim D^\lambda\ \ge\
                 \binom{j-2\nu_1}{r}\dim D^\nu .
$$

**Proof.**

1. **Two lists.** Take disjoint sets $A,B$ of size $\nu_1$. For every $r$-subset $S$ of the remaining letters take all tableaux of shape $\nu$ on $S$. Extend each to shape $\lambda$ in two ways. Put $A$ in the first $\nu_1$ positions of the first row in one list and $B$ there in the other. Place all other unused letters in the rest of that row in either list. This is possible since $j\ge3r$.

2. **Inner products.** Form the matrix of inner products of the two lists of polytabloids. In a common tabloid of terms from subsets $S,S'$ the $r$ letters below the first row must belong to

   $$
                    (S\cup A)\cap(S'\cup B)=S\cap S'.
   $$

   All off-diagonal subset blocks vanish. For $S=S'$, the letters below the top row must form the full set $S$, since the two sets have the same size $r$. No letter of $A$ or $B$ can move down. Each column permutation therefore fixes its top entry. Removing that entry identifies the remaining permutations, with signs unchanged, with those used for $\nu$.

   Each diagonal block is the Gram matrix on a spanning list of $S^\nu$. Its rank is the dimension of the quotient by the radical, even though the list can have repetitions or linear dependencies. Deleting the first row cannot increase the multiplicity of any part. Hence $\nu$ is $p$-regular and [classification](#7_vectors/2_alternating::lem::classification) gives $\dim D^\nu>0$. There are $\binom{j-2\nu_1}{r}$ diagonal blocks. Both lists map into $D^\lambda$ without changing their pairing, so its rank is at most $\dim D^\lambda$. $\blacksquare$

---

## Projective actions

<a id="7_vectors/2_alternating::lem::seven"></a>`lem::seven` << [5_positions/3_batches::def::projective](../5_positions/3_batches.md#5_positions/3_batches::def::projective)

**Lemma (Seven letters detect failure of linearization).**
If a projective action of $A_j$, $j\ge7$, in dimension $h$ has no linearization over the algebraic closure, then
$$
                   h\ge2^{\lfloor j/7\rfloor}.
$$

**Proof.**

1. **Consistency on overlapping sets.** Suppose every natural $A_7$ admits a linear lift. It is unique since every scalar character of this perfect group is trivial. On a common six-set the restrictions of two such lifts agree by perfectness of $A_6$. For an element supported on at most four letters the seven-sets containing its support are connected by one-letter exchanges. Hence its matrix is independent of the chosen seven-set.

   Write $s_i=(i,i+1)$ and $x_i=s_1s_i$ for $1\le i<j$. A presentation of $A_j$ has $x_1=1$ and

   $$
            (x_i^{-1}x_k)^{m_{ik}}=(x_i x_k^{-1})^{m_{ik}}=1,\qquad
            m_{ik}=\operatorname{ord}(s_i s_k).
   $$

   Indeed inverting every generator exchanges the two relation types and defines an involutory automorphism. Adjoin an involution $z$ acting by that automorphism. The generators $zx_i$ of the extension are involutions satisfying the symmetric group relations of the adjacent transpositions. These relations present $S_j$. To see the order bound, move every occurrence of the last generator into one terminal descending word $s_{j-1}s_{j-2}\cdots s_l$, or the empty word.

   In detail, on multiplying this descending word on the right by $s_i$, the cases $i=l-1$ and $i=l$ extend and shorten it. For $i<l-1$ commute the generator to the left, and for $i>l$ the braid relation gives $s_{i-1}$ on the left of the unchanged word. This gives at most $j$ cosets over the preceding generators, including the empty terminal word, and induction gives order at most $j!$. The extension also maps onto $S_j$ by $z\mapsto s_1$, $x_i\mapsto s_1s_i$. Its original index-two subgroup therefore has the asserted presentation.

   Each relation uses at most six letters, so all the chosen generator matrices satisfy it in one seven-set. This yields a linear lift on $A_j$, a contradiction. By conjugacy of the seven-sets, every natural $A_7$ thus fails to linearize in the situation of the lemma.

2. **Disjoint sets.** Choose $\lfloor j/7\rfloor$ disjoint seven-sets. Matrix lifts over the finite field from different factors commute. In fact their commutator is scalar, and fixing the lift from one side gives a character on the other perfect factor. The finite matrix groups generated on the different sets therefore act through their direct product.

   Take a simple subquotient of this product over the algebraic closure. It is a tensor of simple modules of the individual groups. Indeed the ideals from the radicals of the individual group algebras are nilpotent and annihilate it, and the remaining tensor of split semisimple algebras is a product of full matrix algebras.

   A one-dimensional factor would give a character agreeing with the original scalar matrices on the scalar subgroup, since these act by their specified scalars on the subquotient. Dividing every lift by that character would give a well-defined linearization on its seven-set. Every tensor factor has dimension at least two, which proves the bound. $\blacksquare$

---

## The second bound

<a id="7_vectors/2_alternating::lem::second_bound"></a>`lem::second_bound` << [5_positions/3_batches::def::projective](../5_positions/3_batches.md#5_positions/3_batches::def::projective), [def::specht](#7_vectors/2_alternating::def::specht)

**Lemma (The retained-set estimate by linearization).**
Under the hypotheses of [short](#7_vectors/2_alternating::prop::short), the same estimate for an invariant line follows from the seven-letter test and dimension bounds for simple symmetric-group modules.

**Proof.**

1. **Linearization and size.** If linearization is impossible take $u=j$. By [seven](#7_vectors/2_alternating::lem::seven) then $j<7(\log h+1)\le14\log h$. This case includes genuinely projective actions and uses no dimension theorem for symmetric groups.

   Otherwise work over the algebraic closure and let $W$ be the ordinary simple module lifting the dual action. A proper nonzero submodule would be a projectively invariant subspace. The induced module from $A_j$ to $S_j$ consists, as a vector space, of two translates of $W$. Take any simple quotient $Y$ and put $h'=\dim Y$. The first copy cannot map to zero since its translates span. Its map is injective by simplicity. The two images are simple $A_j$-submodules by normality and are either equal or disjoint. In particular,

   $$
       h\le h'\le 2h,\qquad W\text{ is a direct summand of }Y|_{A_j}.
   $$

   This reasoning also works when $p=2$ divides the index.

   By [classification](#7_vectors/2_alternating::lem::classification) label $Y$ and its sign twist by $p$-regular partitions. Choose the one with larger first part, breaking a tie arbitrarily, and write its label as $\lambda=(j-r,\nu)$. Its restriction to $A_j$ has not changed, since the sign is trivial there. We can now apply [KMT](../references.md#references::ref::KMT) to an ordinary simple $S_j$-module. In odd characteristic the parameter in that bound is the maximum of $r$ and a second nonnegative integer. In characteristic two the sign twist is trivial. Thus

   $$
          h'\ge
          \begin{cases}
             2\cdot3^{(r-2)/3} & p\ne2,\\
             2^r & p=2 .
          \end{cases}
   $$

   The row partition $(j)$ gives the trivial module, so $r\ge1$. For odd $p$ and $r\ge2$ we have $\log h'\ge 1+(r-2)\log(3)/3\ge r/2$. For $r=1$ use $h'\ge2$. In characteristic two the stronger inequality $\log h'\ge r$ holds. In all cases

   $$
                    r\le2\log h'\le2(1+\log h)\le4\log h .
   $$

   If $j\le4r$ use $u=j$. Otherwise take $u=2r$, increasing it to $j$ if $j-2r<5$. In the latter exception $j\le2r+4$. In the case $u=2r$ the estimate of [gram](#7_vectors/2_alternating::lem::gram) gives

   $$
    h'\ge\binom{j-2\nu_1}{r}\ge\left(\frac{j}{2r}\right)^r.
   $$

   The bound $\binom{j}{2r}\le(ej/(2r))^{2r}$ follows, for example, by comparing the indicated term of $(1+2r/j)^j$ to $e^{2r}$. Consequently

   $$
     2r+\log\binom{j}{2r}
        \le 2r(1+\log e)+2\log h'\le24\log h .
   $$

   All choices satisfy the announced bound.

2. **Invariant line.** When $u<j$ the columns of length at least two of a tableau of shape $\lambda$ use $r+\nu_1\le2r$ letters. Permutations of the other letters fix the polytabloid, as they affect only entries of the first row outside those columns. Project $Y$ on restriction to the chosen simple constituent. Some polytabloid has nonzero image since the polytabloids span. Enlarge its used letter set to $u$ letters and transport the set to the prescribed one by $A_j$. This gives an invariant line over the algebraic closure.

3. **Descent.** Apply the fixed-vector search in the last step of [short](#7_vectors/2_alternating::prop::short). Its justification uses only the existence of the line over the algebraic closure, which the preceding two steps establish independently. $\blacksquare$
