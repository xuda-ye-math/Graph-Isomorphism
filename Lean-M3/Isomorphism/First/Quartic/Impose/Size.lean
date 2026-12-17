import Isomorphism.First.Quartic.Impose.Wire
import Isomorphism.First.Quartic.Tables.Sizes
import Isomorphism.First.Quartic.Tables.Price

/-!
# Bounds for the descriptors and all visits

One common allowance dominates the number of cells, all unpadded
raw costs and both input sizes of the framing programs. Its polynomial
depends only on the fixed operation rate.
-/

namespace GI.Quartic.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables
open GI.Quartic.Table.Intersections

def quota (r : Rates) (N : ℕ) := allowance r.operation ((Upper.cap N)^2)

theorem quota_poly (r : Rates) : Poly (quota r) :=
  (allowance_poly _).comp (First.Stage.power Upper.cap_poly 2)

theorem room (r : Rates) (N : ℕ) : Upper.cap N ^ 2 ≤ quota r N :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem beyond (r : Rates) (N : ℕ) : Upper.cap N ≤ quota r N :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (room r N)

def initialSize (q : ℕ) := q + (q^7 + (q + ((q + ((4+q^7*3)*q))*q)))

def finalSize (q : ℕ) := q + (q + q^8)

theorem initial_poly : Poly initialSize := by
  have h := First.Stage.power Poly.input 7
  have cell := (Poly.const 4).add (h.mul (Poly.const 3))
  have row := Poly.input.add (cell.mul Poly.input)
  exact Poly.input.add (h.add (Poly.input.add (row.mul Poly.input)))

theorem final_poly : Poly finalSize :=
  Poly.input.add (Poly.input.add (First.Stage.power Poly.input 8))

private theorem flat_bound {I : Type} (f : I → Bits) (l : List I)
    (n : ℕ) (h : ∀ i ∈ l, (f i).length ≤ n) : (l.flatMap f).length ≤ n*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
      Nat.add_comm (n*l.length)]
    exact Nat.add_le_add h.1 (ih h.2)

variable {r : Rates} (j : Case r) {m : ℕ}
    (cs : Fin m → Fin m → List (Answer j.x.acting))

theorem base_bits : (Orbits.bits j.w j.h j.hf).length + 2 ≤ quota r j.N :=
  (Nat.le_add_right _ _).trans ((Upper.bits j).trans (beyond _ _))

theorem common (hm : m ≤ j.size ^ 4) : m+1 ≤ quota r j.N :=
  (Upper.rows j hm).trans (beyond _ _)

theorem visits (hm : m ≤ j.size ^ 4) : (Layer.pairs m).length ≤ quota r j.N := by
  rw [Layer.pairs_length]
  exact (Nat.pow_le_pow_left ((Nat.le_succ _).trans (Upper.rows j hm)) _).trans (room _ _)

theorem operands (hl : ∀ a b, (cs a b).length = 3) (i : Fin m × Fin m) :
    (select j cs i).length ≤ Upper.cap j.N ^ 2 := by
  have h := (j.t.min_measure j.R).trans (Upper.original j)
  rw [select,Fixed.Scope.operands,List.length_map,List.length_cons,hl]
  exact le_trans (by decide : 3+1 ≤ 2^2) (Nat.pow_le_pow_left (by omega) _)

theorem charged (hl : ∀ a b, (cs a b).length = 3)
    (hc : ∀ a b, ∀ z ∈ cs a b, Compact j.w.p z) (i : Fin m × Fin m) :
    Orbits.cost j.w j.h j.hf (replies j.g) (ambientCall j cs i) ≤ quota r j.N := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (Upper.cap j.N)
  exact price (replies j.g) _ _ (j.scope.operands_compact _ (hc i.1 i.2))
    ((Upper.bits j).trans h) ((Upper.original j).trans h) (operands j cs hl i)

theorem answer_bound (z : Answer j.x.acting) (hz : Compact j.w.p z) :
    (j.answer z).length ≤ (quota r j.N)^7 := by
  have h := Orbits.wire_size (base_bits j) (j.scope.send z) (j.scope.send_compact hz)
  change (First.Listed.wire j.R (j.scope.send z)).length ≤ _ at h
  rw [wire_send] at h
  exact h

theorem entry_bound (l : List (Answer j.x.acting)) (hl : l.length = 3)
    (hc : ∀ z ∈ l, Compact j.w.p z) :
    (entry j l).length ≤ 4 + (quota r j.N)^7 * 3 := by
  have h := flat_bound j.answer l _ (fun z hz => answer_bound j z (hc z hz))
  rw [hl] at h
  unfold entry Codec.list
  rw [List.length_append,Codec.nat_length,List.length_map,List.flatMap_map,hl]
  exact Nat.add_le_add le_rfl h

theorem input_bound (hm : m ≤ j.size ^ 4) (hl : ∀ a b, (cs a b).length = 3)
    (hc : ∀ a b, ∀ z ∈ cs a b, Compact j.w.p z) :
    (input j cs).length ≤ initialSize (quota r j.N) := by
  let q := quota r j.N
  let f := fun a b => entry j (cs a b)
  have h := common j hm
  have h' : m ≤ q := (Nat.le_succ _).trans h
  have line (a : Fin m) : (First.Stage.rowBits f a).length ≤ q + (4+q^7*3)*q := by
    have e := flat_bound (f a) (List.finRange m) _ (fun b _ =>
      entry_bound j (cs a b) (hl a b) (hc a b))
    rw [List.length_finRange] at e
    rw [First.Stage.rowBits,List.length_append,Codec.nat_length]
    exact Nat.add_le_add h (e.trans (Nat.mul_le_mul_left _ h'))
  have grid := flat_bound (First.Stage.rowBits f) (List.finRange m) _ (fun a _ => line a)
  rw [List.length_finRange] at grid
  have seed := answer_bound j (Orbit.start j.scope.base)
    (shrink_compact j.scope.base (some (Tables.Input.whole j.scope.base)))
  simp only [input,List.length_append,Codec.nat_length]
  exact Nat.add_le_add ((Upper.degree j).trans (beyond r _))
    (Nat.add_le_add seed (Nat.add_le_add h (grid.trans (Nat.mul_le_mul_left _ h'))))

theorem sheet_bound (hm : m ≤ j.size ^ 4) (grid : j.Grid m)
    (h : (sheet j grid).flat.length ≤ (quota r j.N)^8) :
    (sheet j grid).input.length ≤ finalSize (quota r j.N) := by
  simp only [First.Quartic.Impose.Sheet.input,List.length_append,Codec.nat_length]
  exact Nat.add_le_add ((Upper.degree j).trans (beyond r _)) (Nat.add_le_add (common j hm) h)

end GI.Quartic.Table.Lower.ImposeBlock
