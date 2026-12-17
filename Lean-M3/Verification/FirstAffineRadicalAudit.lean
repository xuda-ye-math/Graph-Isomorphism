import GIMachine.First.Affine.Radical.Result

/-!
# Independent checks of the radical computation

Check that extra fuel leaves the computed state unchanged. Check the
marker count and the exact machine output against the original fixed
table algorithm. Only the six public input registers are provided.
-/

namespace GI.Verification.FirstAffineRadical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.First.Affine.RadicalRun GI.Tables GI.Tables.Fixed

variable {d k a : ℕ} {x : ImageTask d k}

theorem extra_fuel (D : Joint.Locator d a 0) (s : Radical.State x a) (n m : ℕ)
    (h : s.weight < n) :
    (Radical.State.finish D (m+n) s (by omega)).1.toState =
      (Radical.State.finish D n s h).1.toState := by
  let z := (Radical.State.finish D n s h).1
  have hz : RadicalRun.next D z.toState = z.toState := stopped D _ z.finished
  rw [finish_eq, Function.iterate_add_apply, ← finish_eq D s n h]
  exact Function.iterate_fixed hz m

theorem marker_count (D : Joint.Locator d a 0) (x : ImageTask d k) :
    (markers (Radical.compute D x).1.toState).length ≤ (x.b ^ 2 + 1) ^ 2 := by
  rw [markers, List.length_map, computed]
  exact count _ _ _

variable (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hf : Atom.GeneralFinder) (hc : CentralizerComputer r aut)

def output (hd : 5 ≤ d) (x : ImageTask d 10) :=
  let z := (Radical.Cost.run (Prefix.splitRates r a) hd (aut d hd).order x).1
  (Codec.permutation x.b).list.put (z.base.gens.map x.P.subtype) ++
    (Codec.permutation x.b).list.list.put
      (z.columns.map fun c => c.upper.gens.map x.P.subtype)

variable {α : Type} {d : α → ℕ} (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10)

def inputs : Context α where
  Key := Fin 6
  val j i := if j = 0 then ones (x i).b
             else if j = 1 then ones (SplitWork.threshold (x i))
             else if j = 2 then (Codec.permutation (x i).b).list.put ((x i).gens.map (x i).P.subtype)
             else if j = 3 then ones (d i)
             else if j = 4 then ones (x i).N
             else ones (Scales.mk (d i)).P

theorem given : Data (inputs x) x :=
  ⟨⟨Word.input (inputs x) (0 : Fin 6),Word.input (inputs x) (1 : Fin 6),
    Word.input (inputs x) (2 : Fin 6)⟩,Word.input (inputs x) (3 : Fin 6),
    Word.input (inputs x) (4 : Fin 6),Word.input (inputs x) (5 : Fin 6)⟩

include hf hc in
theorem machine :
    ∃ (p : Program) (A b : ℕ), ∀ (s : State) (i : α) (t : ℕ),
      s.reg 0 = ones (x i).b →
      s.reg 1 = ones (SplitWork.threshold (x i)) →
      s.reg 2 = (Codec.permutation (x i).b).list.put ((x i).gens.map (x i).P.subtype) →
      s.reg 3 = ones (d i) →
      s.reg 4 = ones (x i).N →
      s.reg 5 = ones (Scales.mk (d i)).P →
      (∀ j, j < 6 → (s.reg j).length ≤ t) →
      (∀ j, 7 ≤ j → s.reg j = []) →
      RunsTo p s (s.set 6 (output r aut (hd i) (x i) ++ s.reg 6)) (A*(t+1)^b) := by
  have hw : Word (inputs x) (fun i => output r aut (hd i) (x i)) :=
    (computer r aut hf hc).run hd x (given x)
  obtain ⟨p,A,b,h⟩ := hw.compile (fun i => i.val) 6 7
    (fun i => Nat.lt_succ_of_lt i.isLt) (by decide) (fun i => i.isLt.ne)
  refine ⟨p,A,b,?_⟩
  intro s i t h₀ h₁ h₂ h₃ h₄ h₅ bound free
  have key (j : Fin 6) : s.reg j.val = (inputs x).val j i := by
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  exact h s i t key (fun j => by rw [← key j]; exact bound _ j.isLt) free

#print axioms stopped
#print axioms advancing
#print axioms finish_eq
#print axioms RadicalRun.step
#print axioms next_count
#print axioms walk_succ
#print axioms RadicalRun.count
#print axioms computed
#print axioms frame_bound
#print axioms walk_bound
#print axioms rounds_num
#print axioms limit_num
#print axioms separate
#print axioms parts
#print axioms restart_word
#print axioms start
#print axioms record_word
#print axioms RadicalRun.perfect_iff
#print axioms RadicalRun.derived
#print axioms perfect_num
#print axioms next_record
#print axioms next_restart
#print axioms RadicalRun.reindex
#print axioms RadicalRun.branch
#print axioms RadicalRun.strict
#print axioms next_word
#print axioms result_eq
#print axioms RadicalRun.pass
#print axioms walk_word
#print axioms computer
#print axioms extra_fuel
#print axioms marker_count
#print axioms given
#print axioms machine

end GI.Verification.FirstAffineRadical
