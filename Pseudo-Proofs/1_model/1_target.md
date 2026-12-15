---
namespace: 1_model/1_target
imports: []
---

# The graph problem and its uniform bound

The degree bound describes a class of inputs. All choices made by the algorithm, including the degree used in intermediate calculations, must be determined by the two graphs.

<a id="1_model/1_target::def::instance"></a>`def::instance`

**Definition (Graph pair and answer).**
Write $[n]=\{0,\ldots,n-1\}$. A presentation of a finite simple undirected graph $G$ on $[n]$ has one row $r_i$ for each vertex $i$. Row $r_i$ lists the neighbors of $i$ exactly once in arbitrary order. The two graphs $G,H$ have the same order, with presentations $r,s$. A positive answer is a permutation $\sigma$ of $[n]$ satisfying
$$
   \{i,j\}\in E(G)\quad\Longleftrightarrow\quad
   \{\sigma(i),\sigma(j)\}\in E(H)
   \qquad(i,j\in[n]).
$$
A negative answer is correct exactly when no such permutation exists. The order-zero pair has the empty permutation as its positive answer.

---

<a id="1_model/1_target::def::words"></a>`def::words` << [def::instance](#1_model/1_target::def::instance)

**Definition (Input and output words).**
Encode a natural number $j$ by $u(j)=1^j0$. Encode a list by its length followed by the codes of its entries. A vector of specified length uses this list code with that length. A label $i\in[n]$ has code $u(i+1)$. Concatenate $u(n)$ and the codes of the two vectors of rows in vertex order. A negative reply is the bit $0$. A positive reply is $1$ followed by the vector of images in vertex order. Both words must be consumed exactly.

---

<a id="1_model/1_target::def::uniform"></a>`def::uniform` << [def::instance](#1_model/1_target::def::instance), [def::words](#1_model/1_target::def::words)

**Definition (Uniform single-exponential bound).**
Use a deterministic bit machine with finitely many bit stacks and initially zero memory indexed by bit strings. The first stack initially holds the input and the second gives the output at termination. Push, pop, tests and elementary control steps cost one. A read or write of one bit at address $w$ costs $|w|+2$. Charge the input and output lengths in addition to the execution steps.

The target is a **single** program and natural constants $C>0,a,b$ such that for every $n,d\ge0$ and every pair of presentations of graphs of maximum degree at most $d$, the program halts with a correct answer within
$$
                         C\,2^{ad}(n+2)^b
$$
charged steps. The input contains neither $d$ nor an auxiliary certificate. Throughout the proof logarithms have base two.

---

<a id="1_model/1_target::lem::padding"></a>`lem::padding` << [def::uniform](#1_model/1_target::def::uniform), [def::words](#1_model/1_target::def::words)

**Lemma (Measured degree and change of labels).**
Let $\delta$ be the largest row length of either graph, or zero if there are no rows. One may work with labels $1,\ldots,n$ and internal degree $D=\max(5,\delta)$. A bound $C\,2^{aD}(n+2)^b$ on that calculation gives the uniform bound after conversion.

**Proof.**

The first zero delimits each unary field. The lengths then specify how many fields to read. Each row has at most $n$ entries of length at most $n+1$, so the input length lies between $n+1$ and
$$
  3(n+1)+2n\bigl((n+1)+n(n+1)\bigr)\le3(n+1)^3 .
$$
The output length is at most $1+(n+1)^2$. In particular $10$ represents the empty permutation and $0$ represents failure. Shifting every label up by one and converting it to binary takes polynomial time. Shift the images of a returned permutation back down by one. This conjugates the vertex map by the relabeling and preserves the adjacency test.

Every row length is the corresponding degree. Hence $\delta\le d$ and $2^{aD}\le 2^{5a}2^{ad}$ even at $d=0$. The two conversions and computation of the maximum add a fixed polynomial in $n+2$, absorbed by increasing $C$ and $b$. $\blacksquare$
