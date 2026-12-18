import GIReduce.Auxiliary.Normalization.Coordinates
import GITheory.Auxiliary.Normalization.Factor

/-!
# An audit of the permutation phase on explicit cosets

Expand the notion of a short answer and the numerical estimate.
The procedure always receives a full product with all degrees
in range. The small example uses no procedure.
-/

namespace GI.Verification.NormalizationAudit

open GI.Auxiliary.Normalization GI.FiniteAlgebra.Transport
open GI.Position.Batches Equiv

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ}

theorem on_cosets (D : Data π) (l : List G) (hl : listGroup l = ⊤) (K : Subgroup G) (z : G)
    (r : Procedure π (Fintype.card X) (RightSet K z)) :
    let a := (D.normalize l hl (rightSet_ternary K z) r).answer
    (∀ g, g ∈ answers a ↔ g*z⁻¹ ∈ K) ∧
    (∀ c, a = some c → 2^c.generators.length ≤ Nat.card G) ∧
    D.visits l hl r ≤ 2^(8+118*(Fintype.card X*
        (1+Nat.log 2 (1+Nat.log 2 (Fintype.card X+4))))) := by
  intro a
  refine ⟨?_,D.normalize_short _ _ _ _,D.normalize_bound _ _ _⟩
  intro g
  rw [show answers a = _ from D.normalize_exact l hl (rightSet_ternary K z) r]
  rfl

omit [DecidableEq G] [Fintype X] in
theorem product (f : Frame π s) (h : f.Normal) :
    (∑ i : f.Labels, i.val.points.card) ≤ s ∧
    (∀ i : f.Labels, max 8 (Nat.clog 2 (s+2)) ≤ i.val.points.card ∧
      i.val.points.card ≤ (s+threshold s-1)/threshold s) ∧
    ∀ t : f.Product, ∃! g : f.K, ∀ i : f.Labels, h.projection i g = t i := by
  refine ⟨f.total_size,?_,?_⟩
  · intro i
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,threshold,width] using h.sizes i
  · intro t
    obtain ⟨g,e⟩ := h.bijective.2 t
    exact ⟨g,congrFun e,fun k hk => h.bijective.1 ((funext hk).trans e.symm)⟩

omit [DecidableEq G] in
theorem inverse (D : Data π) (x : Path π s) (h : x.frame.Normal) :
    Fintype.card x.frame.Alphabet ≤ s ∧
    (∀ i, Nat.card (x.frame.Factor i) ≤ 2^(2*s)) ∧
    (∀ g, (x.equivalence D h).symm (h.coordinates g) = g) ∧
    (∀ t, h.coordinates (x.back D h t) = t) :=
  ⟨x.frame.alphabet_size, h.factor_order, (x.equivalence D h).symm_apply_apply, x.back_spec D h⟩

section Example

def swaps := [swap (0 : Fin 3) 1,swap (1 : Fin 3) 2]

abbrev H := listGroup swaps

def D : Data H.subtype :=
  ⟨⟨List.finRange 3,List.nodup_finRange _,List.mem_finRange⟩,H.subtype_injective⟩

def flip : H := ⟨swap 0 1,Subgroup.subset_closure List.mem_cons_self⟩

def sign := Perm.sign.comp H.subtype

def odd := RightSet sign.ker flip

def test (g : H) := decide (sign (g*flip⁻¹) = 1)

def trial := D.normalize (internal swaps) (internal_generated _)
  (rightSet_ternary sign.ker flip)
  (terminal (rightSet_ternary sign.ker flip) test (fun _ => decide_eq_true_iff)
    (below (by rw [Fintype.card_fin]; decide)))

#guard trial.answer.any fun c => sign c.rep != 1 && c.generators.length == 1 &&
  c.generators.all fun g => sign g == 1 && g != 1

def empty := D.normalize (internal swaps) (internal_generated _)
  (T := ∅) (fun _ _ _ h => False.elim h)
  (terminal (fun _ _ _ h => False.elim h) (fun _ => false) (fun _ => by simp)
    (below (by rw [Fintype.card_fin]; decide)))

#guard empty.answer.isNone

end Example

#print axioms on_cosets
#print axioms product
#print axioms Data.select
#print axioms GI.Auxiliary.Normalization.terminal
#print axioms inverse
#print axioms Packet.build
#print axioms trial

end GI.Verification.NormalizationAudit
