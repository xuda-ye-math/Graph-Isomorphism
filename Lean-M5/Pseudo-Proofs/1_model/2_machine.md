---
namespace: 1_model/2_machine
imports:
  - 1_target.md
---

# Counting calls to a subroutine

A reduction can make expensive local choices before deciding which questions to send on. Its local work and its number of questions enter the next time bound in different ways.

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

<a id="1_model/2_machine::lem::tree"></a>`lem::tree`

**Lemma (From paths to visits).**
In a finite rooted tree give every child a positive share of its parent's weight, starting with one at the root and using shares summing to one at every internal vertex. If the sum of $\log(1/q)$ over the shares $q$ on any path is at most $B$, then the tree has at most $2^B$ leaves. At depth at most $h$ it has at most $(h+1)2^B$ vertices in total.

**Proof.**

The weight at a leaf is the product of the shares on its path and is at least $2^{-B}$. The leaf weights sum to one, by induction from the leaves. Each vertex lies on at least one such path. Counting the vertices on all paths with multiplicity gives the second bound. Equal shares at a split into $k$ children cost $\log k$ on a path. $\blacksquare$

---

<a id="1_model/2_machine::lem::realization"></a>`lem::realization` << [1_model/1_target::def::uniform](1_target.md#1_model/1_target::def::uniform), [def::dialogue](#1_model/2_machine::def::dialogue)

**Lemma (Executing a closed calculation).**
Suppose all questions in a fixed finite collection of deterministic algorithms on explicit bit strings have been resolved, possibly by terminating recursive calls. If the whole calculation uses $L$ elementary bit and control operations including addressing, input and output, it can be executed by one machine of the specified kind with cost $(L+2)^{O(1)}$.

**Proof.**

Number the finitely many program locations. On a call, store a return location and references to the live data on a stack. On return, restore the references and continue with the result. Use a separate region for each invocation, retaining the result or copying its charged output. A list of the written cells, indexed by invocation and local address, suffices to simulate initially blank work regions. Give the caller access only to the returned data. Shared expressions can be stored as lists of instructions referencing earlier entries.

At most $L$ cells are written and at most $L$ calls entered. Each used address has length at most $L$ before adding the invocation number. A sequential scan of the stored records for one bit access, even with explicit copies of their keys, takes polynomial time in $L+2$. Two stacks allow scans in both directions.

Thus a fixed interpreter with the finite instructions built in suffices. The same scan transfers the complete reply to the second stack in the required order, with all list lengths and all image vectors of [words](1_target.md#1_model/1_target::def::words). This simulation applies **once to the whole execution**. Its fixed polynomial overhead preserves a bound of the form in [uniform](1_target.md#1_model/1_target::def::uniform). $\blacksquare$
