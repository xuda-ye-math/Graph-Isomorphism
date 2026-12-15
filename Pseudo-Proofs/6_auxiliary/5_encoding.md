---
namespace: 6_auxiliary/5_encoding
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/1_fields.md
  - 1_forest.md
  - 2_tables.md
  - 3_representations.md
  - 4_characters.md
---

# Encoding moving projective factors by linear equations

For a given permutation, some tensor factors must follow prescribed transports and others can move freely. We describe all these maps, including singular ones, by intertwining equations. The number of operator coordinates depends only on the small permutation degree when the unknown already respects the orbit summands.

## A path of short coset orbits

<a id="6_auxiliary/5_encoding::lem::prefix"></a>`lem::prefix` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (Splitting along prefixes).**

For $K\le S_s$ one can order the letters so that for each prefix $A$, the group $K$ contains a direct product of groups supported respectively on $A$ and its complement, of index $2^{O(s)}$. An order is computable in $2^{O(s)}N^{O(1)}$ time.

**Proof.**

For $s\le1$ the assertion is immediate. Otherwise use [forest](1_forest.md#6_auxiliary/1_forest::thm::forest) with $\delta=1/6$ and no supplied cuts. Group its independent factors and the fixed singletons into two parts of size at most $2s/3$ each. For $s\ge3$ accumulate parts until first reaching $s/3$. The last increment is at most $s/3$. For $s=2$ use singletons. Recurse in the two independent groups and concatenate their orders.

Fix a prefix of the resulting order. At each split one part is either completely inside the prefix or completely outside it. Keep its entire group. In the other part, if split by the prefix, take the smaller direct product guaranteed by recursion. This gives independent support on the two sides, paying indices on only one path. Its log index is bounded by a constant times $s+(2/3)s+(2/3)^2s+\cdots\le3s$. The whole construction tree has $O(s)$ nodes. $\blacksquare$

---

<a id="6_auxiliary/5_encoding::def::motion"></a>`def::motion` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Definition (Prescribed block motion).**

Let $H\le S_s$ act on a nonempty finite set $I$ with $q$ orbits. For each $i$ take a finite extension $L_i/F$ and nonzero spaces $P_i,D_i$ over $L_i$, of dimensions constant along orbits. On
$$
                  W=\bigoplus_i P_i\otimes_{L_i}D_i
$$
viewed over $F$, prescribe field isomorphisms $\sigma_{i,h}:L_i\to L_{i^h}$ over $F$ and invertible $\sigma_{i,h}$-semilinear maps $d_{i,h}:D_i\to D_{i^h}$ up to target scalars. Successive field maps compose exactly, and successive $d$ compose up to scalar. The input gives all actions and matrices on generators. At $h\in H$ we allow precisely the block maps
$$
                         \bigoplus_i p_i\otimes d_{i,h},
$$
with arbitrary, possibly singular, $\sigma_{i,h}$-semilinear $p_i:P_i\to P_{i^h}$. The tensor sends a pure tensor to the tensor of the two images. Scalar choices in $d$ can be absorbed by $p$.

An encoding consists of a space $R$ with specified summand $W$, an $H$-permutation module $B$, and a linear map $\varepsilon:B\to\operatorname{End}_F(R)$. It must give a bijection by restriction from the solutions $S$ of
$$
                  \varepsilon(v) S=S\varepsilon(v^h)
                           \quad(v\in B)
$$
to the allowed maps at $h$, preserving invertibility in both directions. Fixed vectors must specify $1_R$ and the projection onto $W$.

---

<a id="6_auxiliary/5_encoding::lem::paths"></a>`lem::paths` << [def::motion](#6_auxiliary/5_encoding::def::motion)

**Lemma (From a specified transport to the identity).**

Suppose $s\ge1$, $I$ is transitive, $i_0\in I$, $K=H_{i_0}$, and $m$ is a genuine representation of $K$ on $M$. Fix $h_i$ taking $i_0$ to $i$, with $h_{i_0}=1$.

There is an explicit auxiliary $H$-set of pairs $(i,j)$, with at most $s+1$ orbits and $2^{O(s)}$ pairs per $i$. It has initial and terminal sections over $I$. The following data are available in $2^{O(s)}N^{O(1)}$ time.

- Transports along $h$ agree with $m(h_i h h_{i^h}^{-1})$ on the initial section and with the identity on the terminal section.
- Over each $i$ all pairs are connected to the terminal by edges labeled by transpositions on $2s$ letters. The edge transports are invertible and respect the group transports, with edge labels conjugated by the group.

**Proof.**

1. **Pairs.** Put $J=K\times K$ on two copies of the letters, with $H$ acting only on the first. For each prefix $A$ from [prefix](#6_auxiliary/5_encoding::lem::prefix) let $g_A$ swap the two copies of each letter of $A$. Write $\omega$ for the full swap. Use only the orbits of
   $$
                               (i_0,Jg_A)
   $$
   under right multiplication. Above $i_0$ each such orbit uses the action of $K$ on the first copy. The stabilizer of $Jg_A$ inside $J$ contains the square of the product subgroup for $A$, since $g_A$ normalizes that square. Its index is $2^{O(s)}$, giving the asserted bound at all labels by transport.

   To check the index, write $K_A^0\times K_{\bar A}^0$ for the subgroup from [prefix](#6_auxiliary/5_encoding::lem::prefix). The swap $g_A$ exchanges the two copies of $K_A^0$ and fixes the other two factors. Hence the square of this subgroup lies in $J\cap g_A^{-1}Jg_A$, and its index in $J$ is the square of an index $2^{O(s)}$. Passing to the first copy of $K$ cannot increase the index. There are only $s+1$ prefixes. This controls the number above a label without generating the full coset space of $J$ in $S_{2s}$.

   The initial and terminal sections are $(i,Jh_i)$ and $(i,J\omega h_i)$. They are well defined, equivariant and disjoint. The initial cosets for different $i$ are distinct, as are the terminal ones. Choose a representative $r_j$ for each occurring coset, using $h_i$ and $\omega h_i$ on these lists.

2. **Composing maps.** Whenever both cosets occur, set
   $$
             m_{j,u}=m\bigl(\operatorname{pr}_1(r_j u r_{ju}^{-1})\bigr)
                       \quad(u\in S_{2s}).
   $$
   The argument before projection belongs to $J$. For successive moves $u,v$ the middle representatives cancel, giving $m_{j,u}m_{ju,v}=m_{j,uv}$. At the initial section this evaluates on the first-copy element $h_i h h_{i^h}^{-1}$ of $K$. At the terminal section the element inside $J$ is

   $$
          \omega (h_i h h_{i^h}^{-1})\omega^{-1}.
   $$

   The swap moves it entirely to the second copy, so its first projection is the identity.

   Use an edge from $(i,j)$ to $(i,jt)$ for every transposition $t$ for which that pair occurs, with map $m_{j,t}$. Consecutive prefixes give paths to the terminal, and all their translates are paths. Equivariance follows from
   $$
                   m_{j,t}m_{jt,h}=m_{j,h}m_{jh,h^{-1}th}.
   $$
   Orbit search visits only the displayed pairs. Test cosets by membership in $J$ and evaluate $m$ by [words](2_tables.md#6_auxiliary/2_tables::lem::words). The degree of the transposition domain is $O(s^2)$. $\blacksquare$

---

## Encoding over one field

<a id="6_auxiliary/5_encoding::lem::linear"></a>`lem::linear` << [def::motion](#6_auxiliary/5_encoding::def::motion)

**Lemma (Transitive linear encoding).**

For transitive $I$ and $L_i=F$, there is an encoding with $\dim R\le2^{O(s)}\dim W$ on a permutation domain of size $2^{O(s)}$ common to all such inputs at degree $s$. Construction takes $2^{O(s)}N^{O(1)}$ deterministic bit operations.

**Proof.**

If $s=0$, adjoin one fixed letter before constructing the encoding. This preserves the action and changes every $2^{O(s)}$ allowance by at most a fixed factor. Hence the two sections in [paths](#6_auxiliary/5_encoding::lem::paths) can always be taken disjoint.

1. **Make the transport genuine.** Identify $P_i$ with $P$ by bases and $D_i$ with $D=D_{i_0}$ by the given projective transports along $h_i$ of [paths](#6_auxiliary/5_encoding::lem::paths). In these coordinates $d_{i,h}$ is represented by the projective stabilizer action $d(k)$ at $k=h_i h h_{i^h}^{-1}$. Use orbit search and [words](2_tables.md#6_auxiliary/2_tables::lem::words) to obtain generator lifts. By [inverse](4_characters.md#6_auxiliary/4_characters::cor::inverse) there is a space $T$ of dimension $2^{O(s)}$ with lifts $\tau(k)$ such that
   $$
                M=D\otimes T,\qquad m(k)=d(k)\otimes\tau(k)
   $$
   give a genuine action on $M$. Choose the two matrix lifts in matched pairs. Set $P'=P\otimes T^*$.

2. **Distinguish the copies.** Take $R$ to be $W$ plus one copy of $P'\otimes M$ for every pair $z=(i,j)$ of [paths](#6_auxiliary/5_encoding::lem::paths). Include fixed operators for the identity and projection onto $W$. They force the splitting even for singular maps. By [labels](3_representations.md#6_auxiliary/3_representations::cor::labels) give the pairs distinct equivariant vectors $t_z$ on a common permutation module, padding the extra fixed coordinates to $\lceil\log(s+1)\rceil$. Use the dual permutation basis to prescribe the diagonal operator acting on $z$ by $v(t_z)$ and vanishing on $W$.

   A nonzero solution block from $z$ to $y$ requires $v(t_z)=v^h(t_y)$ for every $v$. Thus $y=z^h$. Conversely every such block respects these equations.

3. **Force the transport.** Include the permutation basis of transpositions on $2s$ letters under conjugation by $H$. For $t$ prescribe the operator along the edges labeled $t$ by $1\otimes m_{j,t}$, zero at missing edges.

   Include two fixed operators acting simultaneously on the terminal copies by $1\otimes E_{11}$ and $1\otimes C$, where $C$ cycles a basis of $M$. Use zero elsewhere. These matrices produce all matrix units $E_{ij}$ by multiplying $E_{11}$ on the two sides by powers of $C$.

   At the terminal over $i$ the solution must be $a_i\otimes1$ by commutation with the matrix units. For arbitrary $a_i\in\operatorname{End}(P')$ the maps $a_i\otimes m_{j,h}$ satisfy every auxiliary equation by the edge identity and the trivial terminal transports. They are unique with those terminal values. Each edge and its transported edge are invertible between the indicated summands, so the equation propagates each block uniquely along the connected paths.

   For an existing edge write $zt=(i,jt)$ when $z=(i,j)$. In block notation the edge equation is $E_{z,t} S_{zt}=S_z E_{z^h,h^{-1}th}$, where $E_{z,t}=1\otimes m_{j,t}$. Knowing $S_z$ determines $S_{zt}$ by multiplying on the left by $E_{z,t}^{-1}$. The explicit formula supplies a solution on all paths, so no cycle can impose an extra condition. This uniqueness uses invertibility of the edge maps only. The unknown $a_i$ may be singular.

4. **Recover exactly the original maps.** Include one fixed operator from $W$ to the initial copies, zero on the other summands, given by the injections
   $$
             \iota_i(p\otimes d)=
                     \sum_l p\otimes e_l^*\otimes d\otimes e_l
   $$
   for dual bases of $T^*,T$. The identity tensor is nonzero in every characteristic. Intertwining forces each original summand into the target $i^h$ and determines its map by the initial block $a_i\otimes d(k)\otimes\tau(k)$.

   In $P$-coordinates consider any block $b$ of $a_i$ acting on $T^*$. The condition on $\iota_i$ requires the tensor $\sum_l e_l^*\otimes e_l$ to map into its own line under $b\otimes\tau(k)$. The map from $b$ to its value on this tensor is injective because the $e_l$ are a basis and $\tau(k)$ is invertible. There is one specified preimage of the tensor itself, namely $\tau(k)^{-T}$ on the first factor. Every possible $b$ is therefore its scalar multiple, including zero. Collecting the scalar multiples over the two $P$-indices gives
   $$
                   a_i=p_i\otimes\tau(k)^{-T}
   $$
   with arbitrary $p_i$, inducing exactly $p_i\otimes d(k)$. The original map determines each $p_i$ by evaluating on a nonzero second factor. It extends uniquely and is invertible precisely when all $p_i$ are.

5. **Cost.** There are $2^{O(s)}$ copies per label, each enlarged by $(\dim T)^2$. The common permutation basis uses the dual label module, the transpositions and a constant number of fixed points. All fields, matrices and orbit data in the construction obey the stated bit bound. $\blacksquare$

---

## Field motion

<a id="6_auxiliary/5_encoding::thm::encode"></a>`thm::encode` << [def::motion](#6_auxiliary/5_encoding::def::motion)

**Theorem (Semilinear encoding).**

Every prescribed block motion admits an encoding with
$$
       \dim_F R\le2^{O(s)}\dim_F W,\qquad
       \dim_F B\le2^{O(s)}+\lceil\log q\rceil .
$$
If solutions are sought inside the product of the full endomorphism algebras of the enlarged orbit summands, the same permutation domain of size $2^{O(s)}$ works for all inputs at degree $s$. The construction takes $2^{O(s)}N^{O(1)}$ deterministic bit operations. Additional operator equations on $W$ may be imposed by extension by zero.

**Proof.**

1. **Field coordinates.** In one orbit take $L=L_{i_0}$. Use the orbit of $(i_0,1_L)$ on pairs $z=(i,\phi)$ with $\phi:L\to L_i$ an $F$-isomorphism, under
   $$
                        z^h=(i^h,\phi\sigma_{i,h}).
   $$
   The number above each $i$ is the order of the stabilizer image in $\operatorname{Aut}_F(L)$. This group is cyclic. The $|F|$-power map has order $[L:F]$ by the root bound on $X^{|F|^j}-X$, and the image of a field generator has at most $[L:F]$ possibilities. Lifting a generator of the image to $H$ bounds the order by the product of its cycle lengths, at most $2^s$.

   The bound depends on the permutation degree because a generator of the cyclic image comes from a **single** stabilizer element. Its order divides the order of that permutation. For cycle lengths $b_i$ the latter is $\operatorname{lcm}_i b_i\le\prod_i b_i\le 2^{\sum_i b_i}=2^s$. This avoids enumerating all field automorphisms when the field degree is a much larger input parameter.

   Use the same additive spaces $P_i,D_i$ with scalars through $\phi$, writing them $P_z,D_z$. The prescribed maps between the new copies are $L$-linear and compose projectively. Each $P_z\otimes_L D_z$ has its canonical $F$-linear identification with the original block, since $\phi$ is onto.

2. **Descent to the original orbit.** Apply [linear](#6_auxiliary/5_encoding::lem::linear) over $L$ to the sum $W_0$ on the pairs, obtaining $R_0$. Restrict scalars to $F$, using the same permutation basis for the operators. Include one fixed operator multiplying by a field generator of $L/F$. Commuting with it forces $L$-linearity, so the equations on the permutation basis also hold on its $L$-span.

   Add the original orbit summand $W_{\rm orb}$ to $R_0$, extending all preceding operators by zero. Include the identity, the projection onto $W_{\rm orb}$ and the map $\Delta:W_{\rm orb}\to W_0$ repeating each original block in all the copies above it, zero on $R_0$. The $\Delta$ equation forces the same induced $F$-linear map on every copy above $i$ and only a block from $i$ to $i^h$.

   An $L$-linear $p_z$ is exactly a $\sigma_{i,h}$-semilinear map in the original coordinates. Use the same fixed representative of $d_{i,h}$ in all copies. Injectivity of $p_z\mapsto p_z\otimes d_{i,h}$ then forces the same $p_i$ throughout. Conversely these choices extend uniquely by [linear](#6_auxiliary/5_encoding::lem::linear), with the required invertibility test.

   Indeed, if $\phi'=\phi\sigma_{i,h}$ and $b\in L$, linearity between the two copies says $p_z(w\phi(b))=p_z(w)\phi'(b)$. Since $\phi$ is onto, this is semilinearity on the original spaces. The map $\Delta$ is injective because it repeats coordinates into a direct sum. Its equation requires equality of these maps after forgetting the scalar structures. There is no division by the number of copies, which could vanish in the field.

3. **All orbits.** Reuse the permutation basis, taking direct sums of the prescribed operators. For unrestricted solutions add $\lceil\log q\rceil$ fixed operators giving distinct binary digits on the enlarged orbit summands. Their equations kill all off-orbit blocks. The projection onto $W$ makes extension of further equations by zero exact.

   Orbit searches compose field maps on bases. All field generation and coordinate changes use [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). The factor from the number of field coordinates per label is at most $2^s$ even for extensions of large degree. Together with the preceding linear construction and the explicit direct sums, this gives both dimension bounds and the asserted time. $\blacksquare$
