import GIMachine.Graph.WitnessSetup
import Mathlib.Tactic.Ring

/-!
# The complete witness-checking program

Every table of the right dimensions is accepted as an input candidate,
including non-injective maps. Its output bit is true exactly for a
bijection preserving adjacency in both directions.
-/

namespace GI.RAM.Witness

open Gate

def check : Gate := all 7 2 6 (all 7 3 6 pair)

def program : Program := .seq setup (Gate.bit check 1)

def testCost (n len : Nat) := allCost n (allCost n (pairCost n len))

def total (n len : Nat) := len + (1 + setupCost n len + (testCost n len + 1)) + 1

variable {n : Nat} (r t : Rows n) (f : Fin n → Fin n)

theorem check_spec (hr : ∀ i, (r i).length ≤ n) (ht : ∀ i, (t i).length ≤ n) :
    Holds check (initial r t f) (checkTable r t f) (testCost n (wire r t f).length) := by
  have h := initial_data r t f hr ht
  apply holds_all (fun i => ∀ j, PairCheck r t f i j) h.order rfl h.toScratch.spare
    (show 7 ≠ 2 by decide) (by decide) (by decide)
  intro i
  have hi := h.set (i := 2) (by decide) (ones (i.val+1))
  apply holds_all (fun j => PairCheck r t f i j) hi.order rfl hi.toScratch.spare
    (show 7 ≠ 3 by decide) (by decide) (by decide)
  intro j
  have hj := hi.set (i := 3) (by decide) (ones (j.val+1))
  exact pair_spec hj i j rfl rfl rfl rfl

theorem run (hr : ∀ i, (r i).length ≤ n) (ht : ∀ i, (t i).length ≤ n) :
    RunsIn program (wire r t f) [checkTable r t f] (total n (wire r t f).length) :=
  ((setup_spec r t f hr ht).seq ((check_spec r t f hr ht).bit 1)).application rfl le_rfl

theorem table_size : (candidate f).length ≤ (n+1)^2 := by
  refine le_trans ((Codec.label n).vector_length_le f (n+1) ?_) ?_
  · intro i
    rw [Codec.label_length]
    omega
  · exact le_of_eq (by ring)

theorem wire_size {G H : SimpleGraph (Fin n)} (hr : Presents r G) (ht : Presents t H) :
    (wire r t f).length ≤ 3*(n+1)^3 + (n+1)^2 := by
  rw [wire, List.length_append]
  exact Nat.add_le_add (GraphEncoding.length_le (G := G) (H := H) ⟨r,t,hr,ht,rfl⟩) (table_size f)

theorem total_mono (n : Nat) {a b : Nat} (h : a ≤ b) : total n a ≤ total n b := by
  have h₁ : containsCost n a ≤ containsCost n b := allCost_mono le_rfl (by unfold fieldFee; omega)
  have h₂ : pairCost n a ≤ pairCost n b := by
    unfold pairCost coreCost fieldFee adjacencyCost
    omega
  have h₃ : testCost n a ≤ testCost n b := allCost_mono le_rfl (allCost_mono le_rfl h₂)
  unfold total setupCost
  omega

theorem total_bound (n : Nat) :
    total n (3*(n+1)^3 + (n+1)^2) ≤ 2048 * (n + 2)^6 := by
  unfold total setupCost testCost pairCost coreCost adjacencyCost containsCost allCost fieldFee
  ring_nf
  omega

theorem check_bound {G H : SimpleGraph (Fin n)} (hr : Presents r G) (ht : Presents t H) :
    RunsIn program (wire r t f) [checkTable r t f] (2048 * (n + 2)^6) :=
  (run r t f (fun i => by simpa using (hr i).1.length_le_card)
    (fun i => by simpa using (ht i).1.length_le_card)).mono
      ((total_mono n (wire_size r t f hr ht)).trans (total_bound n))

theorem accepts_iff {G H : SimpleGraph (Fin n)} (hr : Presents r G) (ht : Presents t H) :
    RunsIn program (wire r t f) [true] (2048 * (n + 2)^6) ↔
      ∃ σ : Equiv.Perm (Fin n), f = ⇑σ ∧ Correct G H (some σ) := by
  rw [← checkTable_iff hr ht f]
  constructor
  · intro h
    simpa using (check_bound r t f hr ht).unique h
  · intro e
    simpa only [e] using check_bound r t f hr ht

theorem rejects_iff {G H : SimpleGraph (Fin n)} (hr : Presents r G) (ht : Presents t H) :
    RunsIn program (wire r t f) [false] (2048 * (n + 2)^6) ↔
      ¬ ∃ σ : Equiv.Perm (Fin n), f = ⇑σ ∧ Correct G H (some σ) := by
  rw [← checkTable_iff hr ht f, Bool.not_eq_true]
  constructor
  · intro h
    simpa using (check_bound r t f hr ht).unique h
  · intro e
    simpa only [e] using check_bound r t f hr ht

end GI.RAM.Witness
