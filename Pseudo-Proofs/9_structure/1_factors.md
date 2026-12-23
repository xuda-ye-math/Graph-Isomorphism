---
namespace: 9_structure/1_factors
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../4_tables/4_match.md
  - ../8_restriction/1_tables.md
---

# Constraints on one nonabelian factor

Keep the fixed partition and the current quotient of [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover). When $K$ has trivial solvable radical, a correction on a normal layer can have many nonabelian coordinates. We first test one coordinate at a time. The choice of layer in [ADS](../references.md#references::ref::ADS) has two uses. Each individual test has a small faithful action, and passing every such test forces a very specific form for the remaining dependencies.

## Which coordinates to test

<a id="9_structure/1_factors::def::layer"></a>`def::layer` << [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Definition (Maximal conjugation images).**
Suppose $K\ne1$ and $\operatorname{Rad}(K)=1$. For each minimal normal subgroup $D$ of $K$ put
$$
         C_D=C_K(D),\qquad Q_D=K/C_D.
$$
Let $\mathcal D$ consist of **all** $D$ maximizing $|Q_D|$. Put $S=\prod_{D\in\mathcal D}D$. We work after checking that every element passes the cross comparison of $A$ projected to $G/S$. If it fails this check, use [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images) immediately.

Each $D$ is a direct product $T^r$ of copies of a nonabelian simple group. Its simple factors are permuted transitively by $K$ since the product of any orbit is normal in $K$. Distinct minimal normal subgroups commute and their product is direct since each is centerless. Conjugation by $G$ permutes $\mathcal D$, so $S\trianglelefteq G$. The action on $\mathcal D$ factors through $P_0$ since $K$ fixes each member. Write $g_D:D\to D^g$ for conjugation by $g$, with maps composed from left to right.

---

<a id="9_structure/1_factors::lem::maximal"></a>`lem::maximal` << [def::layer](#9_structure/1_factors::def::layer), [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover)

**Lemma (Two consequences of maximality).**
For each $D\in\mathcal D$ the following hold.

1. **An original block.** Some $F_\alpha$ maps trivially under $K_0\to K\to Q_D$. Thus $|D|\le |Q_D|\le |L_\alpha|^2$.
2. **No surviving quotient.** There is no surjection $K/S\to Q_D$.

**Proof.**

Identify $Q_D$ with its image in $\operatorname{Aut}(D)$. Every nontrivial normal subgroup of $Q_D$ contains $\operatorname{Inn}(D)$. Indeed, a trivial intersection would force it to centralize all inner automorphisms and hence to fix every element of the centerless group $D$. A nontrivial intersection contains all of $\operatorname{Inn}(D)$ by minimality of $D$.

Consequently under any surjection onto $Q_D$ a finite nonempty family of normal subgroups with trivial intersection has a member with trivial image. Otherwise their images all contain the perfect group $\operatorname{Inn}(D)$. Taking commutators successively still gives an image containing that group, yet the iterated commutator lies in the intersection. This is the argument of [ADS](../references.md#references::ref::ADS), using the same perfect-image calculation as [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images).

1. **An original block.** Apply the observation to the subgroups $F_\alpha$ of $K_0$ in [cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover). The image $Q_D$ is a quotient of a subgroup of $L_\alpha^2$, and it contains a copy of $D$.

2. **No surviving quotient.** Intersect $C_E$ over **all** minimal normal subgroups $E$ of $K$. A nontrivial intersection would contain one such $E$ while centralizing it, contrary to $Z(E)=1$.

   A surjection $K/S\to Q_D$ would therefore induce a map $K\to Q_D$ factoring through $Q_E$ for some $E$. Maximality forces $|Q_E|=|Q_D|$, so $E\in\mathcal D$ and the induced map $Q_E\to Q_D$ is an isomorphism. But $E$ has nontrivial image in $Q_E$ and dies in $K/S$. $\blacksquare$

---

<a id="9_structure/1_factors::lem::joint"></a>`lem::joint` << [def::layer](#9_structure/1_factors::def::layer), [8_restriction/1_tables::def::cover](../8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [2_groups/5_compact::def::compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (The group at a fixed factor).**
Write $G_D$ for the stabilizer of $D$ and $B_D$ for its actual conjugation image on $D=T^r$. Then
$$
      G_D/C_D\hookrightarrow P_0\times B_D,\qquad
      \deg B_D\le 3rd\log d,\qquad r\le 2\log |L_\alpha|
$$
for some original block $\alpha$. All groups in this display belong to $\widehat\Gamma_d$. The data and the action on $\mathcal D$ can be constructed in $(\mathfrak q_d N)^{O(1)}$ work on data of size $N$.

**Proof.**

The common kernel of the block action and conjugation on $D$ is $K\cap C_G(D)=C_D$, normal in $G_D$. The bound on $r$ follows from [maximal](#9_structure/1_factors::lem::maximal). We need no element of $G_D$ to stabilize the particular block furnishing this inequality. Both images are sections of the paired cover, so [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) applies. There is no class assumption on the whole automorphism group of $D$.

Use [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) to list minimal normals, their simple factors and centralizers, and [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) for orders and testing images under generators. Stabilizers and transport between two members of $\mathcal D$ use point stabilizers and orbits on at most $\log |K|$ points.

Conjugation permutes the simple factors of $D$ and gives isomorphisms on them. Identify all copies of each simple type with one model and take the disjoint union of their domains $Y(T)$ by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Any permutation fixing every point fixes each copy and then induces the identity on it. These actions also represent maps between different copies, respecting products and inverses. $\blacksquare$

---

## The necessary comparison

<a id="9_structure/1_factors::def::individual"></a>`def::individual` << [def::layer](#9_structure/1_factors::def::layer), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Definition (Individual constraints).**
For $D,D'\in\mathcal D$ and $u,v\in\{x,y\}$ put
$$
 U^{uv}_{DD'}=
 \{g\in G:D^g=D',\quad g\in C_D A^{uv}_{i,i^g}
                                \text{ for every }i\in I\}.
$$
Multiplication by $C_D$ on the left permits a different adjustment at each row, without changing conjugation from $D$. Every match of $A$ is a match of $U$ in the same direction.

---

<a id="9_structure/1_factors::lem::individual_tables"></a>`lem::individual_tables` << [def::individual](#9_structure/1_factors::def::individual), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Computing the individual constraints).**
The entries of $U$ form four transporter tables on $\mathcal D$. Each entry requires at most one compatible table on $|I|$ rows in a subgroup of $P_0\times B_D$, together with local group calculations.

**Proof.**

1. **Arrow laws.** If $D^g=D'$, then $C_D^g=C_{D'}$. A factor on the left from $C_D$ fixes rows. For successive arrows $g,h$, move the adjustment for $h$ across $g$ and use the composite arrow of $A$ in each row. This proves closure under composition. The same conjugation identity gives inversion, and the identities are present. Nonempty entries are cosets by ternary closure as in [solution_coset](../2_groups/1_presentations.md#2_groups/1_presentations::lem::solution_coset).

2. **Fixing both ends.** If $D'$ is unreachable, return the empty entry. Otherwise choose $z$ with $D^z=D'$. Write a candidate as $h z$ with $h\in G_D$. In $G_D/C_D$ use the row action of $G_D$, which kills $C_D$. With $\pi:G_D\to G_D/C_D$, set
   $$
      T_{ij}=\pi\bigl((A^{uv}_{i,j^z}\cap G_Dz)z^{-1}\bigr).
   $$
   Inside each nonempty entry of $A$, require the image of $D$ to be $D'$. For an entry $B b$ this is transport from $D$ to $(D')^{b^{-1}}$ in $B$. Hence the displayed intersection uses only an orbit and a point stabilizer.

3. **One table.** Before applying $\pi$, these entries obey the rectangle law by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). In the quotient choose arbitrary lifts in the respective entries and project the triple product. This proves compatibility there as well. For $j=i^h$, membership of $\pi(h)$ in $T_{ij}$ is equivalent to $h z\in C_D A^{uv}_{i,i^{hz}}$, since $C_D\le G_D$. Thus apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) on the joint image of [joint](#9_structure/1_factors::lem::joint), pull back including $C_D$ and restore $z$. This constructs the entry on the original cover. $\blacksquare$

---

<a id="9_structure/1_factors::lem::individual_repair"></a>`lem::individual_repair` << [def::layer](#9_structure/1_factors::def::layer), [def::individual](#9_structure/1_factors::def::individual), [8_restriction/1_tables::def::arrows](../8_restriction/1_tables.md#8_restriction/1_tables::def::arrows)

**Lemma (Independent corrections).**
If some element of $G$ fails the cross comparison of $U$, one can return a restriction for $A$ by either a single descent to $G/S$ or direct recovery of the whole cross answer for $U$.

**Proof.**

Project $U$ entrywise. If a failure remains, return the restriction from [images](../8_restriction/1_tables.md#8_restriction/1_tables::lem::images). Otherwise, given $g$ and each $D$, lift $Sg$ in $U^{xy}_{D,D^g}$ to $s^{(D)}g$. Retain only the $D$-coordinate of $s^{(D)}\in S$. The product $s$ of these retained coordinates gives a simultaneous solution $s g$ of $U$. Indeed $s(s^{(D)})^{-1}$ belongs to $\prod_{E\ne D}E\le C_D$, so none of the tests for $D$ changes.

Let $p_D:S\to D$ act identically on $D$ and kill every other direct factor. At the identity, project $U^{xx}_{DD}\cap S$ to $D$ for each $D$. This intersection is a kernel and the projection is read in the direct product by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). Each projected element can be inserted on $D$ with all other coordinates trivial, by the same centralizer argument. Thus
$$
        S\cap\mathcal T^{xx}(U)=
              \prod_{D\in\mathcal D}p_D(U^{xx}_{DD}\cap S).
$$
Now [fibers](../8_restriction/1_tables.md#8_restriction/1_tables::lem::fibers) gives the cross answer of $U$. It is proper by the assumed failure and contains all cross matches of $A$. $\blacksquare$
