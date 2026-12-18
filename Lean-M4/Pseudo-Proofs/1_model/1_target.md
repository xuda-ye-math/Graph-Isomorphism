---
namespace: 1_model/1_target
imports: []
---

# The graph problem and the conditional degree bound

The degree bound describes a class of inputs. All choices made by the algorithm, including the degree used in intermediate calculations, must be determined by the two graphs.

<a id="1_model/1_target::def::instance"></a>`def::instance`

**Definition (Graph pair and answer).**
Write $[n]=\{0,\ldots,n-1\}$. A presentation of a finite simple undirected graph $G$ on $[n]$ has one row $r_i$ for each vertex $i$. Row $r_i$ lists the neighbors of $i$ exactly once in arbitrary order. The two graphs $G,H$ have the same order, with presentations $r,s$. An isomorphism is a permutation $\sigma$ of $[n]$ satisfying
$$
   \{i,j\}\in E(G)\quad\Longleftrightarrow\quad
   \{\sigma(i),\sigma(j)\}\in E(H)
   \qquad(i,j\in[n]).
$$
Write $\operatorname{Iso}(G,H)$ for the set of these permutations and $\operatorname{Aut}(G)=\operatorname{Iso}(G,G)$. In a product $gh$ apply $g$ first.

The answer gives a bit recording whether $\operatorname{Iso}(G,H)$ is nonempty and, when it is, one member $\sigma$. **On either outcome** it also gives lists generating $\operatorname{Aut}(G)$ and $\operatorname{Aut}(H)$, respectively, with at most $(n+1)^2$ permutations in each list. An empty list generates the trivial group. At order zero the bit is one, the map is empty and both lists may be empty.

---

<a id="1_model/1_target::def::words"></a>`def::words` << [def::instance](#1_model/1_target::def::instance)

**Definition (Input and output words).**
Encode a natural number $j$ by $u(j)=1^j0$. Encode a list by its length followed by the codes of its entries. A vector of specified length uses this list code with that length. A label $i\in[n]$ has code $u(i+1)$. Concatenate $u(n)$ and the codes of the two vectors of rows in vertex order.

Start the reply with the bit. If it is one append the vector of images of the chosen map in vertex order. In both cases append the two lists, in source then target order, coding each permutation by its image vector. The lengths of the lists are included even when zero. Parse the input and the output exactly, with no trailing bits. At order zero the answer with empty lists is $1000$. A negative comparison has no witness field.

---

<a id="1_model/1_target::def::rate"></a>`def::rate`

**Definition (Two integer exponents for the degree).**
All logarithms are binary. For natural $d$ put
$$
 r_d=\lceil\log(d+2)\rceil,\qquad
 \mathsf E(d)=d\,r_d,\qquad \mathsf L(d)=d.
$$
For either fixed choice $g\in\{\mathsf E,\mathsf L\}$ and naturals $a,b$ write
$$
 B^g_{a,b}(n,d)=2^{a g(d)}(n+2)^b.
$$
Here $r_d$ is the least natural $j$ with $d+2\le 2^j$. Both exponents and their budgets are nondecreasing in the size arguments, and $\mathsf L(0)=\mathsf E(0)=0$. Since $\log(d+2)\ge1$,
$$
       d\log(d+2)\le\mathsf E(d)\le2d\log(d+2).
$$
The ceiling serves only to give an integer budget. The graph program never reads it.

---

<a id="1_model/1_target::def::uniform"></a>`def::uniform` << [def::instance](#1_model/1_target::def::instance), [def::words](#1_model/1_target::def::words), [def::rate](#1_model/1_target::def::rate)

**Definition (Uniform bound for the complete answer).**
Use a deterministic bit machine with finitely many bit stacks and initially zero memory indexed by bit strings. The first stack initially holds the input and the second gives the output at termination. Push, pop, tests and elementary control steps cost one. A read or write of one bit at address $w$ costs $|w|+2$. Charge the input and output lengths in addition to the execution steps.

Fix the rate $g$. Choose a **single** finite program $P$ and natural numbers $a,b$ before choosing $n,d$, the two graphs or the orders of their rows. For every pair of valid presentations of order $n$ and maximum degree at most $d$, require the full answer of [words](#1_model/1_target::def::words) and
$$
       |w|+c+|y|\le B^g_{a,b}(n,d),
$$
where $w$ is the input, $c$ is the sum of the transition costs until halt and $y$ is the entire output. Only $w$ is supplied. A leading absolute coefficient will be allowed during the calculation.

---

<a id="1_model/1_target::def::witness"></a>`def::witness` << [def::instance](#1_model/1_target::def::instance), [def::words](#1_model/1_target::def::words), [def::uniform](#1_model/1_target::def::uniform), [def::rate](#1_model/1_target::def::rate)

**Definition (Decision with a witness).**
Use the same input, machine, charge and quantifier order as in [uniform](#1_model/1_target::def::uniform). Require the exact output $0$ if every permutation fails the adjacency equivalence. Otherwise require $1$ followed by the encoded permutation of an isomorphism. This word ends before either generator list. A decoder for this specification consumes the whole word. For $n=0$ the answer is $10$, whereas the complete answer with empty lists is $1000$.

Two formulations will be useful for fixed $g,P,a,b$.

1. **Encoded pairs.** For every $n,d,G,H,w$ with both degree bounds and $w$ encoding the graphs, a correct answer is returned within $B^g_{a,b}(n,d)$.
2. **Presented rows.** For every $n,G,H,r,s$ with $r,s$ presenting $G,H$, take $w$ to be their code and $\delta$ their largest row length, using zero for empty families. Running $P$ with simulation limit $B^g_{a,b}(n,\delta)$ must terminate and return the specified word with input, execution and output together within that limit. A simulation limit is a parameter of the interpreter alone.

---

<a id="1_model/1_target::def::fpt"></a>`def::fpt` << [def::witness](#1_model/1_target::def::witness), [def::rate](#1_model/1_target::def::rate)

**Definition (Fixed-parameter consequence).**
In the encoded-pair statement of [witness](#1_model/1_target::def::witness), allow a cost $f(d)(n+2)^b$ for any one total computable positive integer function $f$ and a fixed natural $b$. Both are chosen with the program, before all graph inputs. An arbitrary computable $f$ need not be bounded by a fixed power of $2^{\mathsf E(d)}$.

---

<a id="1_model/1_target::lem::padding"></a>`lem::padding` << [def::uniform](#1_model/1_target::def::uniform), [def::words](#1_model/1_target::def::words), [def::rate](#1_model/1_target::def::rate)

**Lemma (Measured degree and change of labels).**
Let $\delta$ be the largest row length of either graph, or zero if there are no rows. One may work with labels $1,\ldots,n$ and internal degree $D=\max(5,\delta)$. A bound $C B^g_{a,b}(n,D)$ on that calculation gives the same form of bound at every promised $d$ after conversion, with adjusted absolute constants.

**Proof.**

The first zero delimits each unary field. The lengths then specify how many fields to read. Each row has at most $n$ entries of length at most $n+1$, so the input length lies between $n+1$ and
$$
  3(n+1)+2n\bigl((n+1)+n(n+1)\bigr)\le3(n+1)^3 .
$$
An image vector occupies at most $(n+1)+n(n+1)=(n+1)^2$ bits. Put $b_0=(n+1)^2$. Each generator list takes at most $b_0+1+b_0^2$ bits including its length. The whole reply takes at most $1+b_0+2(b_0+1+b_0^2)$ bits. Shifting labels by one and converting them to binary takes polynomial time. Apply the inverse relabeling to all image vectors on return. Relabeling conjugates permutations, preserving adjacency and generation of the two full groups.

The machine can reject malformed words by checking lengths, labels, absence of repetitions and loops, and reciprocity of the two adjacency entries of each edge. It can do this by repeated scans in polynomial time in the word length. For a valid pair every row length is its vertex degree. Hence $\delta\le d$, and
$$
 g(D)=\max\{g(5),g(\delta)\}\le g(5)+g(d),\qquad
 C B^g_{a,b}(n,D)\le C\,2^{a g(5)}B^g_{a,b}(n,d).
$$
The two overheads in the exponent are $15a$ for enumeration and $5a$ for the linear rate. Absorb the constant factor and the two conversions by increasing $C,b$. This works also for graphs with no vertices or no edges. $\blacksquare$

---

## The classification premise

<a id="1_model/1_target::def::models"></a>`def::models`

**Definition (Local family predicate).**
For a group $T$, let $\mathcal L(T)$ mean that at least one of the nine alternatives in the table holds. Every isomorphism is a group isomorphism. Several alternatives may hold simultaneously.

Use $Z(H)$ for the center of $H$. In the table, a **central image** of $H$ means that there exists a surjective homomorphism $H\to T$ with kernel contained in $Z(H)$. When $T$ is nonabelian simple this kernel is exactly $Z(H)$. Indeed, every image of a central element commutes with all of $T$ by surjectivity, and $Z(T)=1$. Thus the map identifies $H/Z(H)$ with $T$. The converse follows by composing such an isomorphism with the quotient map.

| Case | Required model for $T$ |
| --- | --- |
| Cyclic | $C_p$ for some prime $p$. |
| Alternating | $A_t$ on $t\ge5$ letters. |
| Classical | One of the four models in the next paragraph. |
| Suzuki | The Suzuki matrix group over a finite field $F$ with automorphism $\pi$ satisfying $\pi^2(x)=x^2$ for all $x$. |
| Small Ree | The Ree group over a field $F$ of size $3^{2m+1}$ with twist $\operatorname{Frob}_3^m$, for $m\ge0$. |
| Large Ree | Over $F$ of order $2^{2m+1}$, let $H$ be the Wilson group for $\operatorname{Frob}_2^{m+1}$. Require a central image of a group $K$ with $[H,H]\le K\le H$. The case $m=0$ allows the derived group at field size two. |
| Split exceptional | A central image of a Geck group over a finite field for a reduced root pairing with base of Cartan type $G_2,F_4,E_6,E_7$ or $E_8$. |
| Diagram exceptional | For a based reduced root pairing, a diagram symmetry $D$, a prime $p$ and $m>0$, take the group $H$ of fixed points in the split group over $\mathbb F_{p^{me}}$ for the prescribed diagram and field twist. Use $(D_4,3)$ or $(E_6,2)$ for the Cartan type and extension degree $e$. The symmetry preserves the base. The covering statement does not require that its order be exactly $e$. Require a central image of a subgroup of $H$ containing its derived group. |
| Sporadic | A group defined by one of the 26 fixed [presentations](../references.md#references::ref::TauCeti) below. |

The classical models over a finite field $F$ are $\operatorname{PSL}_{n+2}(F)$, the symplectic group on $2(n+1)$ coordinates modulo its center, the special unitary group on $n$ coordinates modulo its center for a nonidentity involution of $F$, and $\Omega(Q)/Z(\Omega(Q))$ for a quadratic form $Q$ with zero radical on a finite space of dimension at least three. Here $n\ge0$ is local to a model. The simple target itself excludes any nonsimple instance. Duplicate descriptions are harmless. There is no uniqueness claim or requirement to remove exceptional isomorphisms.

Only the sporadic models use the pinned TauCeti presentations. Their names are
$$
 \begin{gathered}
 M_{11},M_{12},M_{22},M_{23},M_{24},\quad J_1,J_2,J_3,J_4,\\
 HS,McL,He,Ru,Suz,O'N,\quad Co_1,Co_2,Co_3,\\
 Fi_{22},Fi_{23},Fi_{24}',HN,Ly,Th,B,M .
 \end{gathered}
$$

For each of these fixed presentations let $b_i$ be the order of the presented group if it is finite, and zero otherwise. The number $B=\max_i b_i$ exists without any assertion about which groups are covered by the list.

---

<a id="1_model/1_target::as::classification"></a>`as::classification` << [def::models](#1_model/1_target::def::models)

**Assumption (Local classification interface, covering direction).**
Every finite simple group $T$ satisfies the [local family predicate](#1_model/1_target::def::models) $\mathcal L(T)$. It suffices to quantify over finite groups in the lowest universe. A group on any finite carrier can be transported to a finite ordinal together with its multiplication, inverse and identity.

This is the only premise of the proposed conditional theorem. Every model is specified independently of the group being tested. The assumption gives no order cutoff, generators, automorphism estimate, minimal index bound, recognition routine, algorithm or complexity bound. In particular the graph program has no access to the witnesses in this proposition. This local statement uses the displayed matrix and root group models. A proof that uses another catalogue may instead establish the required estimates directly for its perfect simple factors. That route need not identify every pair of matrix models.

---

<a id="1_model/1_target::lem::sporadic"></a>`lem::sporadic` << [def::models](#1_model/1_target::def::models), [def::uniform](#1_model/1_target::def::uniform), [def::rate](#1_model/1_target::def::rate)

**Lemma (Fixed presentation constants).**
Let $G_i$ be the quotient of the free group by the relators of sporadic presentation $i$. Use the maximum $B$ in [models](#1_model/1_target::def::models). In the sporadic branch we have
$$
             |T|\le B,\qquad |\operatorname{Aut}(T)|\le |T|^{12}.
$$
An estimate of the form $C B^g_{a,b}(n,d)$ above a fixed lower cutoff $B$ extends to all degree bounds if it concerns the same program on the original encodings.

**Proof.**

1. **A fixed maximum.** The maximum is over 26 natural numbers fixed independently of the inputs. If $T$ is finite and isomorphic to $G_i$, then $G_i$ is finite and its cardinal equals that of $T$. This proves the first inequality even without separately establishing finiteness of every presentation.

2. **Generator images.** The 26 presentation records each list at most 12 generators, a finite check on their declarations. The images of free generators generate the quotient. Transport this list to $T$. Two homomorphisms agreeing on the list agree on every word, so an automorphism is determined by a list of at most 12 elements of $T$. This proves the second inequality without group orders from a table.

3. **A fixed cutoff.** If an estimate holds for bounds at least $B$, apply it to the identical input at $\max(B,d)$. This costs at most
   $$
       C B^g_{a,b}(n,\max\{B,d\})
          \le \bigl(C\,2^{a g(B)}\bigr)B^g_{a,b}(n,d) .
   $$
   The first parenthesis is absolute. The constants need not be computed by the graph program. The argument does not justify running a different machine at the larger degree. In the construction the fixed list enters the constants of the group estimates, without a test comparing the input degree with $B$. $\blacksquare$

---

<a id="1_model/1_target::lem::alternatives"></a>`lem::alternatives` << [as::classification](#1_model/1_target::as::classification), [def::models](#1_model/1_target::def::models)

**Lemma (Passing to simple factors).**
Under [classification](#1_model/1_target::as::classification), any finite nonabelian simple section can be treated as an alternating group of degree at least seven, one of the classical or exceptional models, or a group of order at most $\max(360,B)$.

**Proof.**
Apply the covering statement to the section itself, transporting its group structure to a finite ordinal if necessary. The cyclic case contradicts noncommutativity. The two smaller alternating groups have orders $60$ and $360$. In a sporadic case apply [sporadic](#1_model/1_target::lem::sporadic). The other alternatives are precisely the indicated families. The argument provides a mathematical case split. A computation that needs an explicit action must construct it on its given presentation. $\blacksquare$
