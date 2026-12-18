---
namespace: 1_model/2_machine
imports:
  - 1_target.md
---

# Counting calls to a subroutine

A reduction can make expensive local choices before deciding which questions to send on. Its local work and its number of questions enter the next time bound in different ways.

<a id="1_model/2_machine::def::machine"></a>`def::machine` << [1_model/1_target::def::instance](1_target.md#1_model/1_target::def::instance), [1_model/1_target::def::words](1_target.md#1_model/1_target::def::words)

**Definition (Bit program and public words).**
Use the [word convention](1_target.md#1_model/1_target::def::words) for all public data. A pair is encoded by concatenation. A constituent decoder consumes the code of its value and leaves the following suffix untouched. The complete decoder requires an empty suffix.

A program has finite syntax built from a no-operation instruction, bit operations, sequencing, binary tests and loops. Each register holds a stack of bits. Initially register zero holds the input, all other registers are empty and memory is zero at every bit-string address. An empty stack has default top bit zero. Push and pop cost one, as do the steps for sequencing, tests, loop control and the no-operation instruction. Loading one bit from address $w$ or storing one bit there costs $|w|+2$.

Halting means that the list of pending instructions is empty. If the input is $x$, the word in register one at halt is $y$ and the sum of the transition costs is $t$, charge $|x|+t+|y|$. Exhausting a simulation budget without reaching a halting state supplies no evidence for either answer.

---

<a id="1_model/2_machine::lem::rows"></a>`lem::rows` << [def::machine](#1_model/2_machine::def::machine), [1_model/1_target::def::witness](1_target.md#1_model/1_target::def::witness), [1_model/1_target::def::rate](1_target.md#1_model/1_target::def::rate)

**Lemma (One program at all bounds and at the measured degree).**
For either rate $g$, each fixed program $P$ and constants $a,b$, the two statements of [witness](1_target.md#1_model/1_target::def::witness) are equivalent. The equivalence also holds for the complete answer when both output tests use the complete decoder.

**Proof.**

Each transition has positive integral cost. By induction on a halting execution of transition cost $c$, the interpreter with any fuel at least $c$ follows the same steps and returns this cost and final state. At a nonterminal step the cost drops by at least one, while the interpreter uses one unit of fuel. The empty instruction list succeeds even at fuel zero. Conversely, induction on a successful interpreter run gives the halting execution with its reported cost. The interpreter tests exhaustion separately from the bit encoding a negative answer.

Given rows, [padding](1_target.md#1_model/1_target::lem::padding) shows that $\delta$ bounds both degrees. Use the encoded statement with $d=\delta$. The entire charge bounds $c$, so the same budget suffices as fuel. Conversely, unpack the rows from a valid encoding and use the measured statement. As $\delta\le d$, monotonicity of [rate](1_target.md#1_model/1_target::def::rate) enlarges the allowance for the same run. The decoder must succeed and consume all bits in both directions. $\blacksquare$

---

<a id="1_model/2_machine::lem::project"></a>`lem::project` << [def::machine](#1_model/2_machine::def::machine), [1_model/1_target::def::rate](1_target.md#1_model/1_target::def::rate), [1_model/1_target::def::words](1_target.md#1_model/1_target::def::words), [1_model/1_target::def::uniform](1_target.md#1_model/1_target::def::uniform), [1_model/1_target::def::witness](1_target.md#1_model/1_target::def::witness)

**Lemma (Projection to the witness word).**
A program satisfying [uniform](1_target.md#1_model/1_target::def::uniform) can be converted to one for [witness](1_target.md#1_model/1_target::def::witness) with the same degree exponent coefficient and a possibly larger absolute exponent of $n+2$.

**Proof.**
Execute the full program and then copy its first bit to an empty auxiliary stack. If that bit is one, read and copy the unary length of the image vector and precisely that many unary fields. The certified answer determines every delimiter, even for an empty vector. Pop the rest of the old output and transfer the saved prefix back in order. To count unary fields use a second fresh stack, with one marker per remaining field. Fresh registers disjoint from the finite program suffice. Each step uses only stack operations and finite control. The decoder now sees the whole shorter word. On failure the bit is zero and no list length has been copied.

By [padding](1_target.md#1_model/1_target::lem::padding) the complete word has length polynomial in $n+2$. The additional program and the new output length thus cost at most $K(n+2)^j$ for absolute integers $K,j$. Add this to $B^g_{a,b}(n,d)$ and enlarge $b$ to $\max(b,j)+\lceil\log(K+1)\rceil$. Shortening the answer does not change whether a map exists or which witness was selected. $\blacksquare$

---

<a id="1_model/2_machine::lem::normalize"></a>`lem::normalize` << [1_model/1_target::def::rate](1_target.md#1_model/1_target::def::rate), [1_model/1_target::def::uniform](1_target.md#1_model/1_target::def::uniform), [1_model/1_target::def::fpt](1_target.md#1_model/1_target::def::fpt)

**Lemma (Removing an absolute coefficient).**
For either rate and either reply format, a charge bounded by $C B^g_{a,b}(n,d)$ for a fixed positive integer $C$ is bounded by $B^g_{a,b+\lceil\log C\rceil}(n,d)$ with the same program. For the decision and witness format this implies [fpt](1_target.md#1_model/1_target::def::fpt).

**Proof.**
For $j=\lceil\log C\rceil$ we have $C\le 2^j\le(n+2)^j$ also at $n=0$. At $d=0$ both bounds use degree factor one. The function $f(d)=2^{a g(d)}$ is positive and primitive recursive. In the definition of [rate](1_target.md#1_model/1_target::def::rate) the least suitable $j$ can be found by bounded search through $d+2$ since $2^{d+2}\ge d+2$. $\blacksquare$

---

<a id="1_model/2_machine::def::dialogue"></a>`def::dialogue` << [1_model/1_target::def::uniform](1_target.md#1_model/1_target::def::uniform)

**Definition (Ordered computation).**
A computation returns an answer, pays a local charge and continues, or asks a question and continues from its reply. A question specifies its input word and which reply words are valid. A reply may include a choice of representative or a list of generators. Once a procedure is installed, the next operation reads its actual reply. We require correctness and termination along every sequence of valid replies allowed by the procedure.

Write $(w,c,b)$ for upper bounds on the local work, the number of questions asked and the size of each question. Count occurrences in their order of execution, including failed searches and repetitions. Constructing each question, reading the returned data and restoring the caller's answer are local work. An algorithm that produces a reply pays for writing it. A bound on question size alone gives no bound on reply size.

---

<a id="1_model/2_machine::lem::substitution"></a>`lem::substitution` << [def::dialogue](#1_model/2_machine::def::dialogue)

**Lemma (Substitution).**
In a computation with bounds $(w,c,b)$, replace each question by a correct procedure with bounds $(w',c',b')$ valid for the corresponding inputs of size at most $b$. The resulting computation preserves correctness and has bounds
$$
                        (w+cw',\ cc',\ b').
$$
For a complete solver of cost $F(q)$ on question $q$, the corresponding bound is $w+\sum_i F(q_i)$ on the questions actually asked.

**Proof.**

Follow the execution until the first question. A return ends the trace and local charges remain unchanged. At the question, run the replacement, concatenate its list of questions, then follow the continuation selected by the returned value. Induct on the remaining outer trace. Each replacement supplies an allowed reply, so the original correctness and cost assertions apply to precisely this continuation. Summing the work and lengths of the inserted lists proves both estimates. If a question is resolved locally its inserted list is empty. $\blacksquare$

---

<a id="1_model/2_machine::def::port"></a>`def::port` << [def::machine](#1_model/2_machine::def::machine), [def::dialogue](#1_model/2_machine::def::dialogue)

**Definition (Calling convention).**
A block has the same constructors as a program<sup>[machine](#1_model/2_machine::def::machine)</sup> and one additional instruction for a call. Its interface associates a question $q$ with pairs of complete machine states $(s,t)$. A derivation for the block records the starting and ending states, its own transition charge and an ordered list of calls. A call justified by a pair in the interface has local charge zero and the one-element list $[q]$. The derivation may label a transition with mathematical data. Only the encoded state is available to the executing program.

An implementation with fee $F$ is one fixed program which, for every allowed $(q,s,t)$, takes $s$ to $t$ at cost at most $F(q)$. Thus the postcondition includes the saved registers and caller memory. At interfaces with a prescribed answer the ordered list of generators, representative and failure bit must agree as words.

---

<a id="1_model/2_machine::lem::link"></a>`lem::link` << [def::port](#1_model/2_machine::def::port), [def::machine](#1_model/2_machine::def::machine)

**Lemma (Realization by a fixed program).**
In a block derivation with local work $w$ and call list $(q_i)_{i=1}^r$, replace the call instruction everywhere by an implementation with fee $F$. The resulting program has the same initial and final states and transition cost at most
$$
                       w+\sum_{i=1}^r F(q_i).
$$

**Proof.**

Induct on the finite execution derivation. A basic computation is unchanged. A call follows from the implementation condition for its exact pre-state and post-state. In a sequence the first final state is the second initial state, so concatenate the two runs and add the one control step. A test sees the same bit and enters the same arm. A terminating loop test costs one. For a continuing loop, compose the body and the remaining loop derivations and add the test step. The list in each of the two composition cases is concatenated, so the corresponding sums add. At the outermost boundary include the two public word lengths once. $\blacksquare$

---

<a id="1_model/2_machine::lem::tree"></a>`lem::tree`

**Lemma (From paths to visits).**
In a finite rooted tree give every child a positive share of its parent's weight, starting with one at the root and using shares summing to one at every internal vertex. If the sum of $\log(1/q)$ over the shares $q$ on any path is at most $B$, then the tree has at most $2^B$ leaves. At depth at most $h$ it has at most $(h+1)2^B$ vertices in total.

**Proof.**

The weight at a leaf is the product of the shares on its path and is at least $2^{-B}$. The leaf weights sum to one, by induction from the leaves. Each vertex lies on at least one such path. Counting the vertices on all paths with multiplicity gives the second bound. Equal shares at a split into $k$ children cost $\log k$ on a path. $\blacksquare$

---

<a id="1_model/2_machine::lem::realization"></a>`lem::realization` << [1_model/1_target::def::uniform](1_target.md#1_model/1_target::def::uniform), [def::dialogue](#1_model/2_machine::def::dialogue), [def::machine](#1_model/2_machine::def::machine)

**Lemma (Executing a closed calculation).**
Suppose all questions in a fixed finite collection of deterministic algorithms on explicit bit strings have been resolved, possibly by terminating recursive calls. If the whole calculation uses $L$ elementary bit and control operations including addressing, input and output, it can be executed by one machine of the specified kind with cost $(L+2)^{O(1)}$.

**Proof.**

Number the finitely many program locations. On a call, store a return location and references to the live data on a stack. On return, restore the references and continue with the result. Use a separate region for each invocation, retaining the result or copying its charged output. A list of the written cells, indexed by invocation and local address, suffices to simulate initially blank work regions. Give the caller access only to the returned data. Shared expressions can be stored as lists of instructions referencing earlier entries.

At most $L$ cells are written and at most $L$ calls entered. Each used address has length at most $L$ before adding the invocation number. A sequential scan of the stored records for one bit access, even with explicit copies of their keys, takes polynomial time in $L+2$. Two stacks allow scans in both directions.

Thus a fixed interpreter with the finite instructions built in suffices. The same scan transfers the complete reply to the second stack in the required order, with all list lengths and all image vectors of [words](1_target.md#1_model/1_target::def::words). This simulation applies **once to the whole execution**. Its fixed polynomial overhead preserves a bound of the form in [uniform](1_target.md#1_model/1_target::def::uniform). $\blacksquare$
