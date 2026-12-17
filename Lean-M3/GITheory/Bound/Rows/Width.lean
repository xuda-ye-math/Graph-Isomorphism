import GITheory.Bound.Rows.Lookup
import Mathlib.Data.Nat.Log

/-!
# The number of positions in each row

The product of the coordinates assigned to a row injects into
that projected kernel factor. This counts the actual simple
positions, even if the row image has a nontrivial center.
-/

namespace GI.Faithful.Rows

open GI.Simple

variable {G T ι : Type*} [Group G] [Group T] {E : Subgroup G}
    (e : E ≃* (ι → T)) [DecidableEq ι]

private def extend (s : Finset ι) (x : s → T) : ι → T :=
  fun i => if hi : i ∈ s then x ⟨i,hi⟩ else 1

private theorem extend_injective (s : Finset ι) :
    Function.Injective (extend (T := T) s) := by
  intro x y h
  funext i
  simpa [extend,i.property] using congrFun h i.val

theorem count [Finite G] (R : Subgroup G) (s : Finset ι)
    (h : ∀ i ∈ s, component e i ≤ R) :
    Nat.card T ^ s.card ≤ Nat.card R := by
  have hs : supported (T := T) (s : Set ι) ≤ R.comap (value e) := by
    apply supported_le _ _ (Finset.finite_toSet s)
    exact fun i hi => Subgroup.map_le_iff_le_comap.mp (h i hi)
  let f : (s → T) → R := fun x => ⟨value e (extend s x),
    hs (show extend s x ∈ supported (s : Set ι) from fun i hi => dite_eq_right hi)⟩
  have hf : Function.Injective f :=
    fun _ _ he => extend_injective s (value_injective e (congrArg (fun z : R => z.val) he))
  have hu := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at hu

namespace Assignment

variable {e} [E.Normal] [IsSimpleGroup T] [Group.IsPerfect T] [Fintype ι]
    {m : ℕ} (A : Assignment e m) (r : Fin m)

def positions := Finset.univ.filter fun i => A.slot i = r

theorem mem_positions {i : ι} :
    i ∈ A.positions r ↔ A.slot i = r := by
  simp [positions]

theorem positions_power [Finite G] :
    Nat.card T ^ (A.positions r).card ≤ Nat.card (A.rows r) :=
  count e _ _ fun i hi => (A.slot_iff i r).mp ((A.mem_positions r).mp hi)

theorem positions_bound [Finite G] [Finite T] :
    (A.positions r).card ≤ Nat.clog 2 (Nat.card (A.rows r)) := by
  have hu := Nat.clog_mono_right 2 ((Nat.pow_le_pow_left
    (Finite.one_lt_card (α := T)) _).trans (A.positions_power r))
  rwa [Nat.clog_pow _ _ (by decide)] at hu

end Assignment
end GI.Faithful.Rows
