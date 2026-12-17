import GIMachine.First.Compress.Program
import GIMachine.First.Compress.Plain
import GIMachine.First.Seed.Program
import Isomorphism.First.Caller.Resolve.Numbered

/-!
# Checks of the three compression entry points

The bit-level tests expand both request formats, identify the exact
payload of a numbered cover and check the initial accumulator against
the abstract faithful-domain compression function.
-/

namespace GI.Verification.FirstCompressAudit

open GI.Faithful GI.RAM GI.RAM.First

theorem exponents : Compress.Plain.E = 960 ∧ Compress.routine.E = 960 ∧ Seed.solver.b = 960 :=
  ⟨rfl,rfl,rfl⟩

theorem plain (k : ℕ) :
    ∃ (code : Program) (A : ℕ),
      ∀ {n : ℕ} (xs : List (Window.Table n)) (s : State),
        (∀ i, i ≤ 29 → s.reg i = []) → (∀ i, 30+k ≤ i → s.reg i = []) →
        let ys := compressGenerators xs
        RunsTo code (s.set 0 (Codec.nat.put n ++ (Codec.permutation n).list.put xs))
          (s.set 0 ((Codec.permutation n).list.put ys)) (A*(16+n+xs.length)^Compress.Plain.E) ∧
        listGroup ys = listGroup xs ∧ ys.length ≤ n^2 := by
  refine ⟨Compress.Plain.program k,Compress.Plain.A k,?_⟩
  intro n xs s hl hh
  exact ⟨Compress.Plain.run k xs s hl hh,listGroup_compressGenerators xs,
    by rw [pow_two]; exact Window.Compact.short_count xs⟩

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G)

theorem numbered (a b : GeneratorCoset G) (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    let xs := R.gens.map R.action
    let y := a.project R.action
    let z := b.project R.action
    RunsTo (Compress.routine.program k)
      (s.set 0 (Codec.nat.put p ++ ((Codec.permutation p).list.put xs ++
        ((Payload.cosetCodec p).put y ++ (Payload.cosetCodec p).put z))))
      (s.set 0 (R.request a b).payload.encode)
      (Compress.routine.A k*(16+p+xs.length+y.generators.length+z.generators.length)^Compress.routine.E) := by
  rw [R.visible_request]
  exact Compress.run k _ _ _ s hl hh

theorem accumulator (t : Tables.Input G) (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    let w := (t.packet R).encode
    let xs := (Tables.Fibers.compress R R.gens).map R.action
    RunsTo (Seed.solver.program k) (s.set 0 w)
      (s.set 0 ((Payload.cosetCodec p).option.put (some ⟨xs,1⟩)))
      (Seed.solver.A k*(w.length+2)^Seed.solver.b) := by
  let q := t.packet R
  have h := Seed.solver.run k q.body.1 q.body.2 s hl hh
  have e : q.body.1.map Prod.fst = R.gens.map R.action := by
    change (R.gens.map (R.action.prod t.action.toPerm)).map Prod.fst = _
    rw [List.map_map]
    rfl
  rw [e] at h
  rw [Tables.Fibers.compress_map]
  exact h

#print axioms plain
#print axioms numbered
#print axioms accumulator

end GI.Verification.FirstCompressAudit
