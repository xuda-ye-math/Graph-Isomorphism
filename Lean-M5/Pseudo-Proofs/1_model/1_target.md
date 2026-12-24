---
namespace: 1_model/1_target
imports: []
---

# The graph problem and its uniform bound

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

<a id="1_model/1_target::def::uniform"></a>`def::uniform` << [def::instance](#1_model/1_target::def::instance), [def::words](#1_model/1_target::def::words)

**Definition (Uniform quasipolynomial dependence on the degree).**
Use a deterministic bit machine with finitely many bit stacks and initially zero memory indexed by bit strings. The first stack initially holds the input and the second gives the output at termination. Push, pop, tests and elementary control steps cost one. A read or write of one bit at address $w$ costs $|w|+2$. Charge the input and output lengths in addition to the execution steps.

The target is a **single** program and natural constants $C>0,a,b$ such that for every $n,d\ge0$ and every pair of presentations of graphs of maximum degree at most $d$, the program halts with a correct answer within
$$
                         C\,2^{a\lceil\log(d+2)\rceil^2}(n+2)^b
$$
charged steps. The input contains neither $d$ nor an auxiliary certificate. Throughout the proof logarithms have base two.

---

<a id="1_model/1_target::lem::padding"></a>`lem::padding` << [def::uniform](#1_model/1_target::def::uniform), [def::words](#1_model/1_target::def::words)

**Lemma (Measured degree and change of labels).**
Let $\delta$ be the largest row length of either graph, or zero if there are no rows. One may work with labels $1,\ldots,n$ and internal degree $D=\max(5,\delta)$. A bound $C\,2^{a\lceil\log(D+2)\rceil^2}(n+2)^b$ on that calculation gives the uniform bound after conversion.

**Proof.**

The first zero delimits each unary field. The lengths then specify how many fields to read. Each row has at most $n$ entries of length at most $n+1$, so the input length lies between $n+1$ and
$$
  3(n+1)+2n\bigl((n+1)+n(n+1)\bigr)\le3(n+1)^3 .
$$
An image vector occupies at most $(n+1)+n(n+1)=(n+1)^2$ bits. Put $b_0=(n+1)^2$. Each generator list takes at most $b_0+1+b_0^2$ bits including its length. The whole reply takes at most $1+b_0+2(b_0+1+b_0^2)$ bits. Shifting labels by one and converting them to binary takes polynomial time. Apply the inverse relabeling to all image vectors on return. Relabeling conjugates permutations, preserving adjacency and generation of the two full groups.

The machine can reject malformed words by checking lengths, labels, absence of repetitions and loops, and reciprocity of the two adjacency entries of each edge. It can do this by repeated scans in polynomial time in the word length. For a valid pair every row length is its vertex degree. Hence $\delta\le d$, and
$$
 \lceil\log(D+2)\rceil^2
 \le\max\bigl(9,\lceil\log(d+2)\rceil^2\bigr)
 \le9+\lceil\log(d+2)\rceil^2.
$$
Absorb the constant factor and the two conversions by increasing $C,b$. This works also for graphs with no vertices or no edges. $\blacksquare$
