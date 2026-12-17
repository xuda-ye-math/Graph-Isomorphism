import GIReduce.Position.Budget.Entry
import GITheory.Position.Budget.Roster
import GIReduce.Table.Orbit.Combine

/-!
# Turning a verified archive into a numbered compatible table

The table carries a complete generator coset in every cell. A
construction from the archive is valid regardless of how its records
were chosen. The input retains the actual position action on all orbits.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction


variable {F V C : Type*} {H : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)
  [Finite M] [Finite X] (hs : listGroup s = ⊤) (hx : ∀ i, i ∈ xs)
  (hn : xs.length = Nat.card X) (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)
  (hd : xs.Nodup)
  (a : E.Archive w t xs s x y hu hc)

open Tables

abbrev indexRows :=
  roster xs t hx hn hd (productAction (D := D) (U := U) (Y := Y) w t)

def fullCells (i j : (indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd).Index) :=
  let p := indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd
  entry w t xs s a.data (p.atRow i) (p.atRow j)

include hs hl in
theorem fullCells_eq :
    entries (E.fullCells w t xs s x y hu hc hx hn hd a) =
      (indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd).restrict
        (E.table w t x y) :=
  funext fun _ => funext fun _ => E.entry_saved w t xs s x y hu hc hs hx hn hl a _ _

def input : Input (D.batchGroup M U × Y) where
  rows := (indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd).points.length
  action := (indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd).action
  cell := E.fullCells w t xs s x y hu hc hx hn hd a
  compatible := by
    rw [E.fullCells_eq w t xs s x y hu hc hs hx hn hl hd a]
    exact Roster.compatible _ (E.table_compatible hu hc w t x y)

theorem input_exact {I : Finset X} (hI : I.Nonempty) (ht : I.card ≤ t)
    (g : D.batchGroup M U) (v : Y) :
    (g,v) ∈ (E.input w t xs s x y hu hc hs hx hn hl hd a).solutions ↔
      E.passes x y g v.val (E.extraFor w t .budget) := by
  let p := indexRows (D := D) (U := U) (Y := Y) w t xs hx hn hd
  change (g,v) ∈ Matches p.action (entries (E.fullCells w t xs s x y hu hc hx hn hd a)) ↔ _
  rw [E.fullCells_eq w t xs s x y hu hc hs hx hn hl hd a,
    ← E.table_matches hc w t x y hu hI ht (g,v), p.restrict_iff]
  exact ⟨fun h i => h i (mem_points xs t hx hn i),fun h i _ => h i⟩

theorem input_rows :
    (E.input w t xs s x y hu hc hs hx hn hl hd a).rows ≤ 2^rowLog (Nat.card X) t :=
  roster_size xs t hx hn hd (productAction (D := D) (U := U) (Y := Y) w t)

end GI.Position.Batches.Context.Corrections
