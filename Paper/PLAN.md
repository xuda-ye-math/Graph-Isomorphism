# Graph Isomorphism at Bounded Maximum Degree is FPT

## Writing plan for the long paper

The [current manuscript](README.md) follows the [squared-logarithm plan](PLAN-LOG-SQUARED.md). This earlier five-part plan and the [first six-part plan](PLAN-QUASIPOLYNOMIAL.md) record the two preceding drafts.

**Xuda Ye · Deming Chu · Guang Lin**

Editorial proposal, 15 December 2026. Based on [the revised Pseudo-Proofs](../Pseudo-Proofs/README.md) at [`e5e22f8`](https://github.com/xuda-ye-math/Graph-Isomorphism/tree/e5e22f8846e2c98253f6b46fa2ad9e8fb2e75838/Pseudo-Proofs). The migration notes refer to the [previous manuscript](https://github.com/xuda-ye-math/Graph-Isomorphism/tree/e5e22f8846e2c98253f6b46fa2ad9e8fb2e75838/Paper) and its [171-page PDF](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/e5e22f8846e2c98253f6b46fa2ad9e8fb2e75838/Paper/main.pdf). The [new template](main.tex) and [contents](main.pdf) follow the chapter plan below.

Write a research paper with the architecture of a monograph. A reader should meet the theorem on the first few pages, see the reduction on an actual graph, and understand why the exponent of the input size is the difficult part of the problem. Someone who follows the argument all the way through should be able to reconstruct a deterministic algorithm, including the map returned on a positive instance.

One question runs through the book. **Which local choices can we realize simultaneously?** Two neighborhoods can be matched in several ways. Two incidences can lead to the same vertex. Two projections can agree separately and fail to come from one element. Two paths of matrices can prescribe incompatible maps at an endpoint. In each setting, explain the lost information before introducing the construction that preserves it.

### The proposed volume

| Part | Chapters | What the reader can do at the end | Working pages |
| --- | --- | --- | ---: |
| [I. The graph problem](#part-i-the-graph-problem) | 1–3 | Recover a graph isomorphism given full stabilizers of explicitly constructed strings. | 40 |
| [II. Groups, algebras and tables](#part-ii-groups-algebras-and-tables) | 4–6 | Perform the elementary operations, state precisely what the classification supplies, and solve the first version of the local transport problem. | 62 |
| [III. The structure of an intersection](#part-iii-the-structure-of-an-intersection) | 7–10 | Reduce the nonabelian and abelian parts while preserving all correlations and identifying every child task. | 84 |
| [IV. A uniform polynomial exponent](#part-iv-a-uniform-polynomial-exponent) | 11–12 | Prove the transfer theorem and obtain FPT with an elementary choice of local solver. | 28 |
| [V. Single-exponential transport](#part-v-single-exponential-transport) | 13–16 | Replace that solver, recover the stronger bound and finish the proof on the original input words. | 76 |

Allow roughly 290 pages of chapters plus front matter, appendices, references and indexes. These estimates guide the distribution of attention. A complete argument that takes fewer pages is welcome. Keep the title, three authors, affiliations, email footnotes and article-style abstract. Use one numbering system and one bibliography throughout.

[The two bounds](#one-proof-with-two-running-times) · [Notation](#notation-after-the-mathematical-review) · [Opening and voice](#the-opening-and-the-voice-of-the-paper) · [Figures](#figures-that-carry-an-argument) · [Source migration](#migration-from-the-previous-paper) · [Writing order](#writing-and-review-order)

## One proof with two running times

State the target immediately. There is one deterministic program and there are absolute natural constants $C>0,a,b$ such that, for every $n,d\ge 0$, two valid presentations of simple undirected graphs on $n$ vertices of maximum degree at most $d$ can be compared, with a vertex bijection returned on success, within

$$
T(n,d)\le C\,2^{ad}(n+2)^b
$$

charged bit operations. The program receives only the two encoded graphs. It handles disconnected graphs, isolated vertices and the empty pair. In the abstract give the familiar $2^{O(d)}n^{O(1)}$ form for $n\ge 1$ in a single `equation*`. State the polynomial range $d=O(\log(n+2))$ as an immediate consequence. Describe the main theorem as a worst-case upper bound. Claims about optimality, canonization or polynomial time on unrestricted graphs would each require further arguments.

### A change of exposition worth making

The previous paper devotes Sections 6–13 to a local algorithm before the reader knows exactly how it is used. All 18 modules of PP Chapter 6 have just **one result used outside that chapter**, [one subspace with a correcting unit](../Pseudo-Proofs/6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span). It enters at two mathematical applications.

| Consumer | Faithful permutation domain | What must be returned |
| --- | --- | --- |
| [PP 7·5, mixed transport](../Pseudo-Proofs/7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed) | The positions of one batch, of size $O(d)$ | The entire span transporter, merged across translates before the next support test. |
| [PP 7·6, affine transport](../Pseudo-Proofs/7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) | The natural letters of $A_j$, $7\le j\le d$ | A line transporter on the faithful automorphism image, pulled back to the component stabilizer. |

This permits a different reading order. Express the cost of the graph algorithm in terms of that one operation. Obtain a first FPT bound by enumeration at the end of Part IV, then improve the local operation in Part V. **The transfer theorem below is a proposed intermediate result for the new paper.** Its proof needs the explicit cost checks below. The PP proves the strong specialization directly.

### The interface to prove first

Take a faithful permutation group $H\le S_t$, a projective action with specified generator lifts on a finite vector space $V$, and a unital algebra $C\le\operatorname{End}(V)$ commuting with the lifts. Here faithfulness concerns the permutation action only. For two subspaces $U,U'$ find

$$
\{h\in H:U\rho(h)c=U'\text{ for some }c\in C^\times\}.
$$

Return emptiness or a representative, compressed generators of the full source subgroup and a correcting unit for the representative. The field characteristic is included by value in the explicit size $N$. The procedure is deterministic and self-contained. In particular it makes no requests to the outer intersection algorithm.

**First implementation.** Enumerate the permutations of the $t$ letters and keep those in $H$ using a stabilizer chain. For each retained $h$ obtain a generator program and evaluate a lift. Test $U\rho(h)$ against $U'$ by [PP 5·2, the algebra-unit test](../Pseudo-Proofs/5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test) with a one-dimensional second factor. The field and module routines are in [PP 3·1](../Pseudo-Proofs/3_algebra/1_fields.md). Scalars do not change a subspace. Since the lifts commute with the units, $H$ acts on the unit-orbits of subspaces. Thus the successful labels form a transporter coset. Keep the first success $h_0$ and its unit, and sift every successful $hh_0^{-1}$ into the source subgroup. This costs at most $t!\,N^{O(1)}$, including recovery and compression. Handle the trivial group, rank zero and unequal ranks directly.

**Transfer statement to establish in Chapters 7–12.** Fix one of the functions $L(t)=t$ or $L(t)=t\log_2(t+2)$ for the whole calculation. If the operation above costs $2^{O(L(t))}N^{O(1)}$, prove that the graph algorithm costs $2^{O(L(d))}(n+2)^{O(1)}$. Both choices satisfy $L(cd)=O_c(L(d))$ for fixed positive integer $c$. Keep this notation inside the transfer argument.

| Place to check | Required proof |
| --- | --- |
| 7·5 | The cosets examined for a batch contribute to local work. Their union is compressed before the next recursive test. The original bound $2^{O(\omega+d)}$ on visits survives. The work bound becomes $2^{O(\omega+L(d))}N^{O(1)}$. |
| 7·6 and 11·2 | Carry the new factor through affine work. Prove the source estimate for each use and the small-dimension alternative separately. The number and size of short requests remain $\mathfrak{q}_d^{O(1)}N^{O(1)}$, where $\mathfrak{q}_d=2^{\lceil\log_2(d+2)\rceil^2}$ for the internal group parameter $d\ge5$. |
| 11·1–11·3 | Check the task counts, stored covers, short wreath requests and cyclic-kernel solver. A local calculation can be expensive while its output stays short. No list of the enumerated labels crosses a recursive boundary. |
| 11·4 | Prove the recurrence below for **actual** nonterminal calls. Charge rejected candidate degrees to local work. Preserve the same stopping test for both choices of $L$. |
| 12·1 | Apply the graph reduction to the full answers. Replace all requests and simulate the closed calculation once. Reinsert the measured degree and the original labels. |

In the cost chapter distinguish the outer faithful degree $s$ from the inner letter count $t$. Use $d\ge 5$ as the working group parameter in Chapters 4–12. At the graph boundary substitute $D=\max(5,\delta)$ back into the group bound. For constants independent of $s,d$ the recurrence to justify at a nonterminal node has the form

$$
\mathsf{R}_{d,L}(s)\le 2^{O(L(d))}(s+2)^{O(1)}
     +\mathfrak{q}_d^{O(1)}(s+2)^{O(1)}\mathsf{R}_{d,L}(\lfloor s^{3/4}\rfloor).
$$

There $\mathfrak{q}_d<s+2$. A path pays a geometric sum of logarithms of successive degrees, so the tree has polynomially many visits. Summing the local term over those visits preserves the desired dependence on $d$. Multiplying the recursive term by the time for enumerating labels would destroy this reasoning.

At the end of Chapter 12, insert the first implementation and obtain $2^{O(d\log(d+2))}(n+2)^{O(1)}$. At the end of Chapter 16, insert the single-exponential implementation and obtain the announced theorem. The common proof has to work for **every valid compressed answer**. It must be independent of the order of discovered representatives. If this separation fails at any call site, retain the PP order for that argument until it is repaired. Publish the intermediate bound only after its own checks pass.

## Notation after the mathematical review

The main estimate uses only $n$ and $d$. A subscript should tell the reader what stays fixed when the input to a recursive call changes. This matters in Chapter 12, which allows two different local subspace algorithms.

### First pass. Costs that persist across chapters

| Quantity | Notation | Scope |
| --- | --- | --- |
| Graph order, promised degree bound and running time | $n,d,T(n,d)$ | The graph theorem. Measure $\delta$ on the two inputs and pass $D=\max(5,\delta)$ to the group algorithm as in (2.6). |
| Group parameter and rounded logarithm | $d\ge 5$, $r_d=\lceil\log_2(d+2)\rceil$ | Hold $d$ fixed throughout one group calculation. In [2·3](../Pseudo-Proofs/2_groups/3_services.md#2_groups/3_services::def::sizes) the subscript frees $r$ for the number of factors in a product action. |
| Request scale | $\mathfrak{q}_d=2^{r_d^2}$ | Replace the scalar $P$ of (4.20). The letter recalls the quasipolynomial dependence on $d$. Use it for the count and length of requests and for short domains. |
| Local work scale | $\mathfrak{e}_d=2^d$ | Replace the scalar $F_d$ of (4.20). Retain $2^{O(L(d))}$ in the transfer argument, where the elementary choice of $L$ still carries a logarithm. |
| Cost on at most $s$ faithful points | $\mathsf{R}_{d,L}(s)$ | Replace $F(s)$ in (12.12). Both $d$ and the choice in (7.1) persist. The [direct single-exponential proof](../Pseudo-Proofs/11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) uses $\mathsf{R}_d(s)$ since it fixes $L(t)=t$. |
| Log order of a simple factor | $\eta(H)$ and $\eta_d$ | Index both the group-specific maximum from (3.18) and its bound on $\Gamma_d$. Use $\eta=\eta_d$ only within the scope set by (9.3). |

Start with Definition 4.15, then follow the estimates through Chapters 6–8 and 11–12 to the index of notation. In the outlines follow [2·3](../Pseudo-Proofs/2_groups/3_services.md), [4·2](../Pseudo-Proofs/4_tables/2_wreath.md), 7·3–7·6, [8·3](../Pseudo-Proofs/8_height/3_closure.md) and 11·1–11·4. Keep the local groups $P_i,P_B,P_\alpha$, the top $Q$, the polynomial $P(n+2)$ and the field $F$ in their original type. Leave calligraphic letters available for families, classes and sets of solutions. Fraktur marks the two numerical scales. Sans serif marks the cost of a faithful call.

The check at a substitution is

$$
N'\le C\mathfrak{q}_d^aN^b
\quad\Longrightarrow\quad
\mathfrak{q}_d^u(N')^v\le C^v\mathfrak{q}_d^{u+av}N^{bv}
$$

for fixed nonnegative exponents and $C>0$. The comparison needed for local work is $\mathfrak{q}_d\le\mathfrak{e}_d^{O(1)}$. For instance, $\mathfrak{q}_5=512$ and $\mathfrak{e}_5=32$. At every vertex with a recursive child the separate inequality $\mathfrak{q}_d<s+2$ follows from the stopping test. This is the one that controls branching.

### Second pass. Local distinctions

* Keep the position weight $\omega(S)$ of Chapter 7 distinct from the price $\varpi(T)$ of a simple group in Chapters 8–9. In the outlines the price occurs in 8·1–8·3 and 9·2–9·4. The local map in 6·5 and the weights in 7·4, 7·5 and 11·2 are outside that change.
* Review the plain $l$ bounding log order in Section 12.4 alongside the prime $\ell$ in Section 12.1. If the two become hard to tell apart, name the bound $b_G$ and carry it through the size estimate for the disjoint union. Leave unrelated dimensions, local primes and multiplicities alone.
* Compare the displays (4.20), (4.21), (11.13) and (12.12) with their counterparts in the outlines. Recheck the index, the two stopping tests and the sum charging local work once per vertex. Use standard mathematical commands in Markdown. Check actual letter shapes in the offline reader as well as formula parsing. Preserve all published paper destinations until the new edition is online.

## The opening and the voice of the paper

### A possible opening

> Mark a vertex on a path, one edge nearer to the left end than to the right. Make a second copy of the path and place the two marked vertices over one another. For a while we are free to turn either copy around. The vertices we have seen have degree two, and the two arms extending from the mark have exactly the same length in view. The first endpoint settles the orientation.
>
> We can postpone that moment as long as we please. Give the two arms lengths $h+1$ and $h+2$. Even if every visible vertex carries its degree in the original graph, both matches survive out to distance $h$. At distance $h+1$ the shorter arm ends. Its last vertex has degree one, while the vertex opposite it on the longer arm still has degree two.
>
> On a path we need remember only two possibilities. In a rooted binary tree we may exchange the two branches below each internal vertex. A perfect binary tree with $m$ internal vertices admits $2^m$ rooted automorphisms. The group can be specified by giving one exchange at each branch point.
>
> Luks's method gives this observation an algorithmic form. At each distance it preserves all the matches that the graph seen so far permits. The maximum degree limits the permutations available at any one vertex. How much of the cost of maintaining their joint action can be confined to a function of that degree?

In the manuscript cite Luks at this transition. The bit model later pays for actual permutation data. A drawing of the rooted path can return in the final chapter when the algorithm recovers a witness.

### A transition in the middle

> Let $T$ be a nontrivial group. Project the diagonal of $T\times T$ onto either coordinate and one sees all of $T$. Project the whole product and one sees exactly the same thing. The distinction returns as soon as we ask whether the two prescribed values can occur together. On the diagonal the first determines the second. In the product it leaves the second entirely free.
>
> The kernel in our intersection problem has many coordinates, and the two cosets can link them in different ways. A value chosen in one coordinate can travel along a link of the first subgroup and come back along a link of the second. We have to compare its value on return with the one we started with.

### A transition between the two bounds

> We can now put the graphs back on the table. The exponent of their order is fixed. There remains a place where the algorithm still goes through every ordering of a small set of letters. To see what that costs us, consider a single batch. Its letters carry the permutations, but the object being moved is a subspace, and the same change of coordinates must work throughout the comparison. What could tell us that a whole coset of orderings may be set aside at once?

### Returning to the path

> On the marked path, the first endpoint told us which way to turn the second copy. In a general graph there need be no such moment. Several matches may survive every layer, all the way to the last vertex. We can now choose any surviving map that exchanges the roots. Its restriction to the first component is the isomorphism we set out to find.

Make room for a longer discussion where a reader has a choice of plausible approaches. Let an example run far enough for the tempting shortcut to fail. Where there is only a computation, give the computation plainly. Join closely related sentences into sustained paragraphs, alternate the pace of examples and arguments, and let the last mathematical observation of a section motivate the next. Use named proof steps sparingly. Keep statements precise enough to cite without the surrounding essay. A picture can make a constraint memorable. Its proof still belongs in the text.

## Part I. The graph problem

The intended reader knows discrete mathematics, elementary group theory and linear algebra. A complexity theorist should be able to learn the group theory used here. A group theorist should be able to audit the machine model and every recursive estimate. Develop the needed background as part of the argument. Mark expository sections in the reading guide so that an expert can move directly to the statements.

### Chapter 1. Graph isomorphism and the degree parameter

**Sections.** Rooted neighborhoods · The main theorem · What the bound changes · Previous approaches · A guide to the proof.

Begin with the path, the tree and the theorem. Use the Petersen graph in two genuinely different drawings as a first example of the output. Give the permutation and show how one neighborhood is carried to its image. The path explains failure to extend. The Petersen graph illustrates a successful bijection.

Use the same input size at three degree scales. For fixed $d$, a bound $n^{g(d)}$ is polynomial. For $d=\lceil\log_2 n\rceil$, the proposed single-exponential bound gives a polynomial with a fixed exponent. For $d$ comparable to $n$, the general quasipolynomial upper bound is smaller. Distinguish what an upper bound guarantees from a lower bound on the running time of any particular algorithm.

Organize the literature around what each approach retains from the previous calculation. Start with [Luks's 1982 paper](https://ix.cs.uoregon.edu/~luks/iso.pdf), the primitive-group estimates and [Grohe, Neuen and Schweitzer](https://arxiv.org/abs/1802.04659). Discuss Babai's result both as a point of comparison and as an input on small domains. Treat the $n^{O(\log d)}$ estimate of [Hajiaghayi and JafariRaviz, version 2](https://arxiv.org/abs/2611.01399v2) as a preprint comparison and check for revisions before release.

Separate the chronology of the bounded-valence algorithm from the chronology of the FPT question. [Neuen's survey, pp. 1 and 5](https://epub.uni-regensburg.de/78630/1/1-s2.0-S1574013726000274-main.pdf#page=5), points to Downey and Fellows's 1999 book and describes the parameterized question as open at the time of the survey. The 1982 date alone cannot date its first explicit formulation. Check the original sources before making a priority claim.

Close with a two-page account of the strategy and a diagram. Give the reader three routes through the volume.

- **For the main idea**, read Chapters 1–3, the transfer statement and its application in Chapter 12, then the final argument in Chapter 16. This route assumes the intervening technical results.
- **For a complete proof of FPT**, read Chapters 1–12, including the elementary implementation in Chapter 6.
- **For the precise exponential dependence**, read the whole main text. A reader interested in subspace transport alone can take the preliminaries in Chapters 2–6 and go directly to Chapters 13–16, stopping before the return to graphs.

### Chapter 2. Computation and fixed-parameter tractability

**Sections.** Problems and witnesses · Encodings and bit cost · Polynomial and quasipolynomial bounds · XP and FPT · Adaptive reductions · Counting visits.

Develop the distinction between a decision problem and a search relation. Give a verifier for a proposed permutation. Define input length, bit complexity, uniformity and parameterized running time. Explain the order of the quantifiers in FPT and the computability requirement on the parameter function. Contrast $d!\,n^3$, $n^d$ and $2^d n^3$ by varying $d$ at fixed $n$ and then allowing $n$ to grow. Briefly place GI in the usual decision framework. Keep unrelated complexity classes out of the proof.

Specify the exact graph words, the negative bit, the encoding of an empty witness, zero-based input labels, and one-based internal labels. Read the actual maximum degree $\delta$ and use $D=\max(5,\delta)$. Prove the polynomial encoding and decoding costs and the constant loss at small degree. Give a worked example with two differently ordered adjacency lists.

Define the bit machine and its addressing charge. Prove the substitution lemma for computations that continue from the actual answers they receive. If local work, question count and maximum question size are bounded by $(w,c,b)$, show where $(w+cw',cc',b')$ comes from. Include a failed query, an adaptive query and the cost of reading replies. Prove the weighted-tree bound, then the single simulation lemma for a closed calculation. These results serve both recursions.

### Chapter 3. From neighborhoods to permutation groups

**Sections.** Orbits and transporters · Compact descriptions · Quotients and composition factors · One layer of flags · Component matching and witnesses.

Introduce right actions by imposing two successive constraints. Derive $H_xz$ and the translated second target $v^{z^{-1}}$. Explain stabilizer chains, generator compression, straight-line programs, kernels, full preimages and the difference between a faithful domain and a set carrying a further action. Give the definitions of compatible tables and internal coset intersection. Introduce composition series and prove the closure of $\Gamma_d$ and $\widehat\Gamma_d$ needed by the graph calculation. Save detailed classification results for Chapter 4.

Prove the graph reduction here with a specified string-stabilizer subroutine. For flags $f=(a,y)$ and $g=(b,z)$ the **one** string on all ordered pairs, including the diagonal, has entries

$$
c_i(f,g)=\bigl([y=z],\deg y,[\{y,z\}\in E]\bigr).
$$

Show that every extension preserves the string and that every surviving flag permutation induces an extension. Preserve the kernel on the string positions. Try target roots in the remaining components of the right size, remove one successful pair, and prove the invariant on multiplicities. Derive $\sum_C n|C|=n^2$ stabilizations as an upper bound. Treat isolated vertices and the empty graph explicitly. End with the exact output still owed by the group algorithm. The group calculation is installed in Chapter 12.

## Part II. Groups, algebras and tables

### Chapter 4. Finite simple groups and effective quotients

**Sections.** Minimal normal subgroups · The classification theorem · Automorphisms and faithful actions · Primitive groups · Algorithms in quotients · Mass and subgroup chains.

Begin with $T^r$ and the diagonal example. Work from the elementary abelian and nonabelian cases of a minimal normal subgroup to chief factors, subdirect products, blocks and primitive actions. Compare a presented quotient with a cover having additional composition factors. Return to the independent symmetric groups on flags to explain why that distinction matters here.

Give the classification of finite simple groups (CFSG) a proper exposition. State the families precisely, introduce classical and exceptional groups of Lie type, explain central quotients, small parameters, accidental isomorphisms, the Tits group and the 26 sporadic groups. Give a short family table with one explicit example of a natural action and one example where abstract type and supplied action differ. Explain $A_5$ and the exceptional role of $A_6$ before using the natural action for $j\ge7$. Use [Wilson's book](https://webspace.maths.qmul.ac.uk/r.a.wilson/TFSG.html) for orientation and precise theorem sources for the results actually invoked.

Distinguish three kinds of input throughout the chapter.

| Question | Required treatment |
| --- | --- |
| What can a simple factor be? | State the classification and the conventions used to handle overlapping descriptions. |
| What numerical estimate follows? | Prove or cite the particular fact about outer automorphisms, generating pairs, primitive groups, base size or minimum index. Spell out exceptions and constants. |
| What can be found from generators? | Give the deterministic algorithm or its exact external theorem, the representation on which it acts, the output and the uniform cost. Existence of a group action alone supplies no algorithm. |

Develop short point tests, faithful automorphism domains, the primitive order bounds and the additive masses. Include the string-to-intersection calculation on small domains, the short wreath construction and the quotient operations. Explain when a power of a polylogarithm is absorbed. Prove the strict-subgroup-chain estimate used again in Chapter 13. [Seress's text](https://www.cambridge.org/core/books/permutation-group-algorithms/199629665EC545A10BCB99FFE6AAFD25) is a useful bridge from the examples to computational group theory.

### Chapter 5. Finite fields, algebras and modules

**Sections.** Explicit fields · Modules and endomorphisms · The radical and matrix blocks · Module isomorphism · Solvable transport.

Use upper triangular two-by-two matrices over a finite field as a recurring example. Their strictly upper triangular ideal has square zero. Two units can have identical diagonal data and act differently on a row vector. Compute this difference now and keep the example for Chapter 16. Develop the necessary parts of modules, simple and semisimple objects, endomorphism fields, idempotents, tensor products, scalar extension and descent.

Give the algorithms for factoring, constructing extensions, finding norm preimages, recovering radicals, splitting algebras and comparing modules. Separate abstract structure theorems from the steps that produce bases, maps and units. Show why the characteristic, charged by value, stays within budget at each call site. End with the passage from a line condition to a vector condition and the precise scope of the solvable-group algorithm.

### Chapter 6. Compatible tables and local actions

**Sections.** Ternary closure · Sparse labels · Short wreath requests · Supports and lifts · A unit on a subspace · Batch tables and exactness.

Return to the graph string as an example of a table. Follow three entries around a rectangle. Prove the sparse matching and wreath reductions, with an explicit check that an auxiliary group created in a merge never becomes the base for unbounded wreath iteration. Then explain why one label can act both on the positions and on data above them.

Develop short supports, separation modulo units, projective lifts, the two-copy module argument for testing a specified coefficient, and the reconstruction of the full answer from relaxed batch entries. Work out the difference between equality on a position and equality in its fiber. State when a call is relative to a further intersection routine and when the whole calculation is local.

End with the single-subspace problem and its elementary solution. Prove the required conditions on outputs before introducing the two possible bounds on time. Keep the exact construction of the cost-sensitive batching in Chapter 7.

## Part III. The structure of an intersection

The two main ingredients of this part can be developed independently. Chapter 7 explains which large linear actions can arise from small permutation descriptions. Chapter 8 assigns a height to groups that shrink during an intersection. They meet in Chapters 9 and 10.

### Chapter 7. Vector transport from permutation actions

**Sections.** Affine equations · Chief factors and tensor coordinates · Alternating representations · Two permutation orbits · Two levels of tables · Returning to the affine action.

Begin with an affine equation and the simple case of a translation kernel. Develop the ingredients in dependency order before proving the general solution. Draw one elementary abelian normal section, its module and an endomorphism constituent. Follow the same original permutation points through subgroups, images, summands and changes of field. Prove the two-orbit estimate $\prod_i\mu(T_i)\le a^4$ in its precise setting, then the active-factor bound $\sum_i r_i\log\mu(T_i)=O(\log(a+2))$ for the indicated active factors. Distinguish these two results from the fourth tensor power used in the coordinate construction.

Use the elementary proof on disjoint blocks of five letters for alternating factors. Develop the batch hierarchy on the original positions. For a batch of $O(d)$ letters, solve one span condition across the translates and compress its answer before the next recursion. Prove why the common coefficient survives the support comparisons. Work out the telescope for the number of children independently of the price of solving the span condition.

In the nonprincipal affine case draw the extra coordinate one that turns vectors into lines. This is the second use of the local solver. End with the full affine transporter and three separate estimates for work, number of short requests and request length. State the source and small-dimension versions separately. Keep the two cost choices visible only where they affect the work.

### Chapter 8. A height for finite groups

**Sections.** Products and sections · Prices of simple groups · A coarse bound · A dominant factor · Large alternating supports · Characteristic witnesses.

Compare $T$, $T^k$ and a group permuting $k$ copies of $T$. A direct product can have many composition factors that can all be removed together. This is the reason for seeking a maximum law on products in addition to an additive measure of work.

Build the new height from the beginning. For a nonalternating simple group put $u=\lfloor\log_2|T|\rfloor$ and use the capped integer square root $\min(u,\lfloor\sqrt{C_*^2u}\rfloor)$. For alternating groups use the piecewise linear binary scale $\chi$ and the precise type thresholds. Explain the spare units required for signs at the type change. Give the integer algorithm for each comparison.

Keep the range of the simultaneous induction visible. Prove the coarse estimate from the largest price plus $128\sqrt{\log |G|}$ only in its stated range. Explain why this error is too large when one factor dominates, and analyze the layers below that factor. Prove the separate strict drops and the large-support exception before closing the induction. Finish with section monotonicity, the product and extension laws, $h(G)\le 2^{45}\log_2 b$ for $G\le S_b$, $b\ge2$, and the computation of characteristic witnesses on the required presentations. Retain the central-extension and tensor arguments used by Chapter 10.

### Chapter 9. Nonabelian layers and linked projections

**Sections.** A specified quotient · Links between simple factors · The first projected intersection · Alternating supports · Alignment and restoration · The second intersection.

Start with the diagonal example from the opening pages. Work one small system of linked rows by hand, including a contradictory return along a cycle. Define the ordinary task and identify which upper group, kernel coordinates, maps and original cosets must be retained. Prove the propagation law for each side and across both sides.

Choose the characteristic layers once at the parent. Treat the first nonabelian layer, then the large alternating factors with the remaining abelian part. Explain why taking a fresh height witness halfway through would change the estimates. Give the upper intersections, including paired copies, and prove which distinguished orbits must move together. Every enlargement of an ambient group needs a description of the original coupled subset and a proof of how it is restored. End with the number, mass, sections and potential drops of the actual children.

### Chapter 10. The abelian discrepancy

**Sections.** The difference of two lifts · Nonprincipal equations · Principal equations · Homogeneous splitting · Preliminary intersections.

Take a pair agreeing modulo a normal subgroup and compute the defect after multiplication. Derive the cocycle law with right actions before giving its coordinates over a prime field. Explain why a trivial kernel action, a nonprincipal cocycle and a principal cocycle lead to different computations. For a principal equation exhibit the translation that gives ordinary vector transport.

Show exactly when a homogeneous task is terminal. In the split case account for up to $b^2$ vector tasks of simple dimension $u/b$ and one preliminary task. Keep the pairings of coordinates, handle large characteristic factors and restore both direct and split inputs. End by tabulating the masses, charges and changes of potential. The next chapter should be able to count the tasks from those stated results without reconstructing their group theory.

## Part IV. A uniform polynomial exponent

### Chapter 11. Counting one structural reduction

**Sections.** Three kinds of tasks · Rank and depth · The fourth-power sum · Covers and sources · The cost of one reduction.

Name the three questions in ordinary prose before abbreviating them as ordinary intersection (C), preliminary intersection (R) and homogeneous vector transport (V). Give a decreasing lexicographic rank for actual child calls. Explain why an R-to-C conversion can preserve potential and why a run of V-to-V steps is finite. Prove the logarithmic bound for the counted C and R steps.

Show the reason for the fourth power on one line. At a splitting V node of mass $m$ with $b\ge2$, assign weight $4m^4$ to V and the fourth power of mass to R. The child weight is bounded by

$$
4b^2(m/b)^4+m^4\le 2m^4.
$$

Prove the full count, including zero or terminal cases. Keep the very large absolute exponents in the proof so that a reader can check them. They do not determine a practical exponent for an implementation.

Trace each permutation source in the affine computations back through explicit covers, and prove the current top, local degree and record-size estimates. Display one representative request inside $(J\times B\times Z)\wr S_q$ with $q\le d$. Distinguish the ambient representation from the constrained input cosets. Finish with a single proposition giving the local work, number of external requests, bit length of each and log orders of the indicated groups.

### Chapter 12. Smaller faithful actions and the FPT theorem

**Sections.** Small logarithmic order · A cyclic kernel · Cutting orbits · Two reductions · The recurrence · The witness algorithm.

Solve the small-order problem, including the cyclic normal subgroup, without invoking the faithful recurrence. Display the chain of calls ending at the irreducible-image case. Show where the small-dimension estimate suffices without a permutation source.

Cut each orbit at the first block of size at most $\sqrt{s}$. Preserve the original two cosets in the enlarged group. The first reduction bounds the logarithms of group orders. A second, starting with trivial top, produces faithful domains of size at most

$$
\mathfrak{q}_d^{O(1)}\sqrt{s}\,(1+\log(s+2))^{O(1)}.
$$

Draw the action of a group square twice. The faithful action on two disjoint copies has degree $2v$. The Cartesian square of size $v^2$ is used only for a local binary-string test. Carrying the latter into the next recursion would spoil the estimate.

Prove the two stopping rules. Solve directly when $s+2\le \mathfrak{q}_d$, with separate trivial cases, and recurse on a candidate $v$ only if $v^4\le s^3$. Prove that a rejected candidate lies in the direct range $\mathfrak{q}_d^{O(1)}$. Bound every fresh request by its own faithful degree. Keep saved lifts and return maps with the parent. Solve the recurrence, pass to arbitrary denominators, recover compatible-table answers and install the string-stabilizer procedure of Chapter 3.

Finish the transfer theorem on the original word encoding. Give the first complete FPT proof with the factorial solver. Revisit the path from Chapter 1 and identify the step that produces the vertex map. Then locate the only two uses of the operation to be improved. A reader stopping here should have a complete mathematical proof of the intermediate theorem.

## Part V. Single-exponential transport

### Chapter 13. Restricting a permutation group on a fixed set

**Sections.** The subspace problem again · Two commuting unit corrections · A persistent forest · Necessary restrictions and exact answers · The cost of recursion.

Begin with the equation $LX\rho(h)c=Y$ for row bases of two subspaces. This explains the two independent correcting algebras and the opposite multiplication on the left. Handle a specified label first. Explain how words, scalars, unit lifts, compressed replies and fresh field coordinates are represented.

Develop the normalization forest and prove the bound on the product of the indices that are actually enumerated. A necessary restriction to a proper coset can leave no successful label at all. Return to the original problem on that coset. Distinguish this continuation from splitting into all translates at normalization.

Move the abstract counting argument of [PP 6·17](../Pseudo-Proofs/6_auxiliary/17_recursion.md) here, immediately after the first two auxiliary modules. It is a conditional statement about any procedure satisfying the stated alternatives. Prove it before constructing such a procedure. The alternatives are a terminating smaller restriction, polynomially many probes on the same letters with charged dimension at most $m/b^{1/16}$ for a common $b\ge2$, or at most $2^{O(t)}$ calls on at most $3t/4$ letters with charged dimension bounded by $2^{O(t)}m$. Here the number of same-letter probes is polynomial in $b$ with an absolute exponent. State the exact alternatives, including translated requests, in the paper.

Draw probes and a possible continuation as siblings. Charge field extensions by $m[F:F_0]$. Bound the sum of the fresh letter counts, strict subgroup changes, depth of contracted chains, leaf weights, restored chain lengths and bit lengths. End with the precise sufficient conditions for $2^{O(t)}N^{O(1)}$ work. Chapters 14–16 must satisfy them one branch at a time.

### Chapter 14. Projective actions and two commuting algebras

**Sections.** Detecting orbits · Prescribed scalars · Semilinear motion · Independent projections · Descent to a common algebra · Prescribed maps.

Explain projective lifts by multiplying two chosen lifts and observing the scalar discrepancy. Develop a common permutation domain that detects orbit partitions, small representations with prescribed scalar action, and the linear equations encoding moving semilinear blocks. Track both the field and the dimension through each conversion.

Compare what can be achieved on each side separately with what can be realized on both sides. Prove the reduction to a spanning history, keep the previous kernels and obtain strict descent of the common algebra where required. Work a fixed rectangular component over the original field. End by showing how a prescribed map gives a smaller relaxation or a restriction, including the exceptional outcomes. Identify exactly which alternatives of Chapter 13 are used.

### Chapter 15. Paths and simultaneous changes of coordinates

**Sections.** Moving centers · Paths of matrix components · Batches of constraints · Subfields and scalars · Synchronization · Semisimple comparison.

Begin with two copies of the same line and two distinct target lines in a plane. Each match is possible separately. A common invertible transformation cannot send a single line to two different images. Then draw two paths with one endpoint and write down the two requirements on the same endpoint map.

Explain how paths compose, how a long path can be shortened and why a word acting trivially on the labels can still contribute a nontrivial tuple of scalars. Develop the batch comparisons and subfield forms. Prove the joint condition over all occurrences of a center, retaining simultaneous scalars instead of projecting them independently. Work through the large and small cases of the synchronization argument. Finish the semisimple comparison with the precise dimensions and numbers of recursive requests, including those on branches that fail.

### Chapter 16. Radical lifting and the single-exponential bound

**Sections.** One radical layer · A normalized restriction · The exact transporter · A common unit for a list · The main theorem · Further questions.

Return to the triangular example of Chapter 5. Lift a congruence through one radical layer. Identify the remaining source subgroup, the maps into the quotient and the ideal giving a strict subalgebra. Prove that the simultaneous matrix system is necessary and sufficient. Iterate through the radical. Account for the work of each branch of the normalized restriction under the hypotheses proved sufficient in Chapter 13.

Obtain the exact two-unit vector transporter and then the one-subspace result, including zero rank, scalar choices and recovery of the correcting unit. Give the ordered-list theorem as a further result using the diagonal image of the same algebra on a direct sum. Explain why the denominator acts harmlessly on subspaces. This stronger formulation can be read independently of the graph application.

Conclude with a short proof of the theorem stated in Chapter 1. Verify the two application domains, substitute $L(t)=t$ into the transfer theorem, recover $C2^{ad}(n+2)^b$ and record the polynomial range. End on the returned vertex bijection. A brief discussion can ask about subexponential dependence on $d$, the polynomial exponent and the verification of the stronger quantitative bound. Give the scope of the existing formal result accurately.

## Figures that carry an argument

Give each major chapter a visual question. Decide on a drawing only after writing the sentence that uses it. Prefer a few carefully labeled lines and regions to a page of boxes. The following is a first selection. Combine or omit panels where the prose makes the same point more clearly.

| Chapter | Proposed plate | What the reader should be able to check |
| --- | --- | --- |
| 1 | A marked path at two successive radii, followed by two drawings of the Petersen graph | Which local match fails, then how to read an actual witness. Keep the running time in the text. |
| 2 | A small adaptive computation with a failed test and two possible replies | Which branch is executed and where the cost of writing the answer belongs. |
| 3 | A new layer, the split incidences and the corresponding string matrix | Why two flags must end at the same new vertex and where edges inside the new layer are recorded. |
| 4 | A quotient action beside its permutation cover, with one kernel shaded | Which group has restricted composition factors. Use a separate family table for CFSG. |
| 5 and 16 | A triangular matrix and its image modulo the radical | What is still undetermined after matching the two diagonal entries. Reuse the same coordinates in the lifting chapter. |
| 6 | An occupied rectangle of labels and a regular fiber over a position | The source and target of each factor in the ternary product. |
| 7 | A pair of permutation orbits and an enlarged view of one batch | Where the original source degree is retained and where one span test ends. |
| 8 | The graph of $\chi(t)$ through three powers of two, beside $\log_2 t$ | The slopes, the equality at powers of two and the direction of the rounding inequalities. |
| 9 | Two partitions of the same row set and a cycle alternating between their links | How an assigned value returns to its starting row and why it has to agree there. |
| 10–11 | A homogeneous split into vector and preliminary tasks, then a preliminary conversion to an ordinary task, with masses | Why the square of the branching parameter is affordable in the fourth-power sum. Draw only legal child types. |
| 12 | The block cut, followed by two disjoint copies and a separate Cartesian square | The difference between the size of a recursive domain and a temporary test. |
| 13 | The same forest before and after a subgroup change, alongside the tree of probes | Which splits enumerate representatives and which cuts keep one necessary coset. |
| 14–15 | Two paths of matrix blocks meeting at a single endpoint | Which change of coordinates is shared and where the simultaneous scalar condition is imposed. |
| 16 | Two ways of answering the same subspace question, feeding one graph algorithm | Which term in the time estimate changes. End with the recovered map on the opening example. |

### A worked design for the first technical figure

Take a root $r$ adjacent to $a,b$. Both $a$ and $b$ are adjacent to both $y$ and $z$, and $y$ is adjacent to $z$. These seven edges are the entire graph. For the step from radius one to radius two, order the flags as $(a,y),(b,y),(a,z),(b,z)$. In the right panel use $E=(1,3,0)$ and $A=(0,3,1)$.

$$
\begin{pmatrix}
E&E&A&A\\
E&E&A&A\\
A&A&E&E\\
A&A&E&E
\end{pmatrix}
$$

Draw a swap of the two flags at $a$ alone. It breaks the class containing $(a,y),(b,y)$. Eight entries change, precisely the ordered pairs with one flag at $a$ and the other at $b$. Performing the corresponding swap at $b$ as well preserves the string and induces the transposition of $y$ and $z$. Have the reader trace the two permutations in the matrix before the proof that the test is sufficient in general. The caption can read “The four incidences at a new layer and the string on their ordered pairs. The two shadings indicate the values $E$ and $A$.”

Draw mathematical figures as vector graphics, preferably TikZ with text set by the manuscript. Use the same symbol in the drawing, caption and adjacent display. Pair color with line style, shape or direct labels so that grayscale print remains readable. Check incidence matrices, permutations and scalar relations against the examples. Keep a prose equivalent wherever the proof uses the picture. Keep the full source dependency graph with the editorial material. The reader needs a few pictures of mathematical objects.

## Migration from the previous paper

The previous table of contents has 20 numbered sections, an appendix and references. In the 171-page build, Sections 6–13 occupy pages 43–93 and the graph reduction starts on page 163. The revised proof changes the number and order of the tests, the height estimates and the accounting of actual calls. Reuse a proof only after rechecking its statement and its callers.

The table assigns every proof module a home. In the last column, bare names refer to `sections/*.tex` in the old source and `uNN` to `proof/uNN.tex`. The names in this table are editorial references only.

| New chapter | PP source | Old text to compare and decision |
| --- | --- | --- |
| 1 | [1·1](../Pseudo-Proofs/1_model/1_target.md), [12·1](../Pseudo-Proofs/12_graph/1_main.md) for the headline | `introduction`. Rewrite the overview and literature comparison after the proofs stabilize. |
| 2 | [1·1–1·2](../Pseudo-Proofs/1_model/2_machine.md), 2·1 graph time | `introduction`, `services`. Give words, charges, ordered calls and simulation independent proofs. |
| 3 | [2·1](../Pseudo-Proofs/2_groups/1_presentations.md) through agreement, [12·1](../Pseudo-Proofs/12_graph/1_main.md) through the flag reduction | `groups`, `graphs`. Replace the old three filters and $12n^2$ count by one string per layer and at most $n^2$ calls. |
| 4 | 2·1 binary, product and absorption, [2·2–2·4](../Pseudo-Proofs/2_groups/2_sections.md) | `groups`, `actions`, `services`, `mass`. Add CFSG exposition and distinguish recognition from size estimates. |
| 5 | [3·1–3·2](../Pseudo-Proofs/3_algebra/1_fields.md) | `algebra`, `solvable`. Audit fields, characteristic costs, constructive decompositions and the line test. |
| 6 | [4·1–4·2](../Pseudo-Proofs/4_tables/1_labels.md), [5·1–5·4](../Pseudo-Proofs/5_positions/1_support.md) | `tables`, `wreath`, `supports`, `lifts`, `batches`, `ordinary`. Add the elementary implementation. |
| 7 | [7·1–7·6](../Pseudo-Proofs/7_vectors/1_slots.md), with the first proof in 7·2 | `slots`, `alternating`, `coordinates`, `sources`, `entries`, `affine`. Rewrite the two uses of single-subspace transport under the stated cost assumption. |
| 8 | [8·1–8·3](../Pseudo-Proofs/8_height/1_prices.md), apart from the three supplementary results below | `prices`, `linear`, `height`. Replace the old projective-degree price, the estimates depending on it and the computational tests. |
| 9 | [9·1–9·4](../Pseudo-Proofs/9_structure/1_matching.md) | `matching`, `kernel`, `alignment`, `components`. Reconcile parent witnesses, the two stages and the child count. |
| 10 | [10·1–10·3](../Pseudo-Proofs/10_abelian/1_equations.md) | `equations`, `homogeneous`, `preliminary`. Recheck paired copies and the restoration of original constraints. |
| 11 | [11·1–11·2](../Pseudo-Proofs/11_bounds/1_tasks.md) | `tasks`, `reduction`. Separate termination, mass, record length, source bounds and calls. |
| 12 | [11·3–11·4](../Pseudo-Proofs/11_bounds/4_intersection.md), 12·1 stabilizer service | `small`, `intersection`, `graphs`. Prove transfer, the direct stopping cases and the first FPT consequence. |
| 13 | [6·1–6·2](../Pseudo-Proofs/6_auxiliary/1_forest.md), [6·17](../Pseudo-Proofs/6_auxiliary/17_recursion.md) | `u01`, `u02`, `u17`. Prove the conditional recursion theorem before the construction. |
| 14 | [6·3–6·8](../Pseudo-Proofs/6_auxiliary/3_representations.md) | `u03`–`u08`. Verify projective defects, fields and the dimension of the fixed rectangle. |
| 15 | [6·9–6·14](../Pseudo-Proofs/6_auxiliary/9_centers.md) | `u09`–`u14`. Expand the common-endpoint and simultaneous-scalar arguments. |
| 16 | [6·15–6·16](../Pseudo-Proofs/6_auxiliary/15_layers.md), [6·18](../Pseudo-Proofs/6_auxiliary/18_algorithm.md), [12·1](../Pseudo-Proofs/12_graph/1_main.md) main theorem and corollary | `u15`, `u16`, `u18`, `graphs`, `conclusion`. Close the restriction proof, separate one subspace from the list theorem and return to the graph input. |
| A | [7·2](../Pseudo-Proofs/7_vectors/2_alternating.md) from the tabloid construction onward | `appendix`. Give the independent proof via partitions, modular representations and the separate projective argument. |
| B | [8·2](../Pseudo-Proofs/8_height/2_linear.md) projective degree estimate, linear height corollary and small-index calculation | `linear`. Keep the supplementary proofs if independently useful. The central-extension and tensor lemmas stay in Chapter 8. |

Add a short reference appendix for the external theorems, a symbol index with scopes, an algorithm index with inputs and outputs, and a subject index. A brief note on formal verification can report the exact hypothesis and conclusion separately. All mathematical results required for the main proof must already be stated and justified where used.

## Independence of the published paper

**A reader must be able to remove the entire Pseudo-Proofs directory and still read, build and check the paper.** Every new argument has a proof in the paper. Every external theorem has a conventional citation and a statement giving the hypotheses actually used. No step is discharged by the notes, their dependency diagram, a website or a proof assistant. The paper has its own notation, numbering, bibliography, figures and proofs.

Keep provenance in TeX comments only. Give paths relative to the repository root and the exact semantic identifier. Put the source revision in the master file and repeat it locally if a passage uses another revision. Place a comment immediately before the definition, theorem or part of the proof that uses it. For example,

```tex
% PP revision e5e22f8846e2c98253f6b46fa2ad9e8fb2e75838
% PP Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::lem::extension
% PP Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::flags
```

When a statement is split, repeat its comment at each destination with a short indication of the part. When several statements are fused, give each exact source. Use `% New argument` for the factorial implementation and the transfer estimate, with the relevant sources of their ingredients. Keep machine paths, PP identifiers and editorial crosswalks out of printed text, navigation, metadata and captions. No TeX file should read a Markdown file or require a generation script tied to the notes.

The current [dependency index](../Pseudo-Proofs/dependencies.html) and an independent count of the Markdown anchors give 53 mathematical modules, 339 mathematical entries and 21 source entries. Of the 339, the existing index marks 42 links to the older paper as related material. Review those first. The other destinations still need a mathematical comparison. Matching a label establishes where to look.

For the proposed order, assign the primary proof of each entry to the chapter in the migration table. Of 1,428 distinct directed references **between mathematical entries**, the only three pointing to a later chapter come from `7·5 def::oracle`, `7·5 prop::mixed` and `7·6 thm::vector`. All three target `6·18 lem::span`. In Chapter 7 cite the problem, output and cost hypothesis introduced in Chapter 6. Prove the two concrete instantiations separately. The conditional recursion result moved to Chapter 13 uses only earlier results and the first two modules of its own part. This check concerns explicit links. Implicit uses, changed costs and mathematical correctness still require review.

### External theorems and formal verification

Start from the [source notes](../Pseudo-Proofs/references.md) and [current bibliography](references.bib). Keep a record of the version, page or theorem number, precise hypotheses, representation, determinism, output, dependence of the polynomial exponent, and location of each use. Mark background references separately. Prioritize the following checks.

- State the string isomorphism theorem for a group given by generators and explain full-coset recovery. Distinguish Babai's quasipolynomial result from the more specific exponent in Helfgott's analysis. Identify exactly where an arbitrary fixed quasipolynomial exponent suffices.
- Check the particular operations in Kantor–Luks and the class restrictions in Luks–Miyazaki. Identify the solvable group at the application of Proposition 3.17 and charge the characteristic. Verify that the denominator of a cover is allowed to be arbitrary.
- State the primitive-group alternatives, small degrees and exceptions where the estimates are applied. Give a separate source for each nontrivial consequence of classification. Explain the difference between finding a generating pair and proving that one exists.
- In the optional second proof for alternating groups, distinguish linear symmetric-group modules, restriction to an alternating group and projective lifts. Verify the independent proof still works if the second proof is removed.

The [M2 theorem](../Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) gives a uniform bound of $2^{a d^4}(n+2)^b$ under [the specified classification hypothesis](../Lean-M2/GITheory/FPT/Classification.lean#L20). The same program and constants apply to the graph specification and the direct interpreter run. The single-exponential estimate of Part V remains to be formalized. Explain the distinction once in the verification note, separate from the proof. Retain an accurate declaration of AI use and the authors' responsibility for the manuscript.

## Writing and review order

Start with the passages most likely to change the architecture. A chapter is ready for integration when its reader can identify the input, recover the full output, locate the cost argument and trace each external hypothesis. For an expository chapter, use its worked examples and stated results as the test.

| Stage | Draft | Check before proceeding |
| --- | --- | --- |
| 1. Test the separation | The elementary solver of Chapter 6, the two applications of Chapter 7, the work and request estimates of Chapters 11–12 | Write out both substitutions through the mixed computation, affine computation, small-order solver and final recurrence. Confirm there is no factorial factor in branching, record length or reply size. |
| 2. Write a sample of the book | The opening and Chapters 2–3 with the path, flags and string matrix | Check the encoding, both directions of the extension lemma, disconnected components and the worst-case call count. Give the chapter to a reader who knows graphs but little group theory. |
| 3. Establish the foundations | Chapters 4–6 and the first version of the external theorem list | Check original statements against their use. Work one quotient and one module example by hand. Test zero subspaces, trivial groups and auxiliary actions with a nontrivial kernel. |
| 4. Prove the structural estimates | Chapters 7 and 8, then 9 and 10 | Verify that the height induction closes under sections and that every vector source, projected subgroup and child charge is actually available. Remove both supplementary appendices in a reading copy. |
| 5. Close the first bound | Chapters 11–12 in full | The proof of the intermediate theorem must use only Chapters 1–12. Recover a witness, the absolute polynomial exponent and the factorial parameter bound. |
| 6. Prove the stronger bound | Chapter 13 first, Chapters 14–15 next, then 16 | Match each recursive case to an alternative proved affordable in Chapter 13. Check field conversions, shared maps, probe counts, strict drops and recovery of units. Check both uses of the final solver against the same interface. |
| 7. Finish the public text | Rewrite Chapter 1, the abstract, conclusion, appendices, source notes for editors, bibliography and indexes | Compare every statement, equation, diagram and example with the proofs as finally written. Update the summary and the proof locations only after the chapter order is stable. |

### Typesetting and revision

Use `\documentclass[oneside,openany]{report}` with `\part` and `\chapter`, opening chapters on the next page. Keep the existing paper size, margins, fonts, mathematical macros and author information. Preserve existing semantic labels when their meaning survives. Give the headline theorem a stable identifier, number technical results and equations by chapter, and provide a short contents page plus detailed PDF bookmarks. Keep the chapter titles descriptive and the section titles short.

Use one master file and separate chapter files. Keep a long construction in several input files when useful, independent of the visible headings. Retain the present published version while drafting. Add diagrams to a self-contained figure directory when the text using them is ready. A change of document class requires a check of title footnotes, abstract, contents, theorem counters, appendices and bibliography.

Run six passes, in order, over each part and once over the assembled work.

1. **Logic.** Read without the notes. Check quantifiers, all return paths, loss of correlations, base cases, termination and both cost substitutions.
2. **Evidence.** Reconcile all source anchors and new arguments, including the 42 older related destinations. Check theorem-level citations, versions and qualifications of formal verification.
3. **Notation.** Reserve $n,d$ for the graph theorem. Keep the measured degree, internal parameters, distinct domains, dimensions, fields, masses and prices local to the arguments that use them.
4. **Exposition.** Read the text surrounding the displays continuously. Remove unnecessary proof headings. Expand the exact point at which a new definition answers a question raised by the previous example.
5. **Compression.** Keep a proof once. Refer back to reused estimates with `\eqref` and to results by stable labels. Omit adjacent restatements and avoid forward equation references.
6. **Production.** Check all references, figure labels, bookmarks and line breaks. Build from the paper directory alone and inspect the complete PDF at reading size and in grayscale. Check that deleting all provenance comments has no effect on the published mathematics.

The final reading test is simple. A reader should be able to explain why the set of surviving choices is a coset, why the tree of faithful calls has polynomial size, and where the factorial dependence on the degree disappears. Each answer should lead to a short, identifiable passage of the paper and a complete proof behind it.
