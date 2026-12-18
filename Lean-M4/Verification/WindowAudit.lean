import GIReduce.Bound.Window.Length
import GIReduce.Table.Fixed.Prefix.Structural

/-!
# Independent checks of the verified full-window adapter

This statement spells out composition order, orientation and the entire
price expression. Both the empty and singleton domains force the trivial
permutation to be returned in a successful coset.
-/

open GI GI.Faithful GI.Faithful.Window

example : ∃ c : ℕ, ∀ q : Task,
    let r := Bridge.algorithm.run q
    (∀ g : Equiv.Perm (Fin q.n),
      g⁻¹ ∈ (GeneratorCoset.interpret r.1).solutions ↔
        q.shift⁻¹ * g ∈ Subgroup.closure {h | h ∈ q.gens} ∧
          ∀ i : Fin q.n, q.mark i = q.mark (g i)) ∧
    (∀ z, r.1 = some z → z.generators.length ≤ 2*q.n*(2*q.n)) ∧
    r.2 ≤ 100 * (q.n+1)^6 + 60 * q.gens.length * (q.n+1)^2 +
      2^(c*(Nat.log 2 q.n + 1)^8) := by
  obtain ⟨c,hc⟩ := Bridge.priced
  exact ⟨c,fun q => ⟨(Bridge.correct q).1,(Bridge.correct q).2,hc q⟩⟩

example (q : Task) (h : q.n ≤ 1) : (Bridge.algorithm.run q).1 ≠ none := by
  have : Subsingleton (Fin q.n) := ⟨fun i j => Fin.ext (by omega)⟩
  have hs : q.shift = 1 := Subsingleton.elim _ _
  have hm := ((Bridge.correct q).1 1).mpr
    ⟨by rw [hs,inv_one,mul_one]; exact Subgroup.one_mem _, fun _ => rfl⟩
  intro hn
  rw [hn] at hm
  exact hm

#print axioms GI.Faithful.Window.Bridge.realized
#print axioms GI.Faithful.Window.Bridge.correct
#print axioms GI.Faithful.Window.Bridge.priced
#print axioms GI.payload_of_structural

open GraphIso.Cost GraphIso.TM

example (q : Task) : ∃ tr : Trace Signature.empty,
    Runs Ctx.empty.O (Closed.solver.proc Ty.denote)
      (Closed.entry Ty.denote (Closed.input q)) (Closed.output q) tr ∧
    tr.localCost ≤ (Bridge.algorithm.run q).2 ∧
    Bridge.decode q (Closed.output q) = (Bridge.algorithm.run q).1 ∧
    (ser Closed.inputType (Closed.input q)).length ≤ 16 * (q.n+1)^2 * (q.gens.length+1) ∧
    (ser Closed.outputType (Closed.output q)).length ≤ 16 * (q.n+1)^4 := by
  obtain ⟨tr,hr,hc⟩ := Closed.execution q
  exact ⟨tr,hr,hc,Closed.decode q,Closed.encode_length q,Closed.answer_length q⟩

#print axioms GI.Faithful.Window.Closed.machine
#print axioms GI.Faithful.Window.Closed.certificate
