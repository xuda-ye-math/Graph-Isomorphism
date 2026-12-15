import GIReduce.Algebra.Finite.Cost.Preimage.Chain
import GIReduce.Algebra.Finite.Cost.Search

/-!
# Charging the center test on the derived layer

The compressed layer list has at most s² entries. Thus at most s²
normal closures are needed, each on at most s²+1 relations, in
addition to the measured scalar arithmetic for the kernel chain.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Dispatch
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    (N : Frame p P) (a d : List N.G)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ listGroup a)
    (hc : listGroup a ≤ N.central (listGroup d))

section Center

variable [IsMulCommutative (N.algebra (listGroup a))]

def center : List N.G × ℕ :=
  let _ := (N.algebraData a).decEq
  let m := chain (N.restrict d) (N.characters a d hd hc)
  (m.1.map (listGroup d).subtype,m.2)

theorem center_spec :
    (center N a d hd hc).1 = N.centerList a d hd hc ∧
    (center N a d hd hc).2 ≤ d.length * units (Fintype.card P) (Nat.card P * Nat.card P) := by
  let _ := (N.algebraData a).decEq
  have := N.finite_algebra (listGroup a)
  have h := chain_spec (N.restrict d) (N.characters a d hd hc)
  erw [N.characters_length a d hd hc] at h
  exact ⟨congrArg (List.map (listGroup d).subtype) h.1,h.2⟩

end Center

def centerUnits (s : ℕ) := s*s*units s (s*s)

variable {N} (X : N.Stage) (hn : 0 < N.dimension)

def fieldCost [IsDomain (N.algebra X.A)] : ℕ := by
  have := N.dimension_pos_iff.mp hn
  have := N.algebra_commutes X.commutes
  have hA : X.A.Normal := X.normalA
  have hE : X.E.Normal := X.normalE
  have hC : X.C.Normal := N.central_normal X.E
  let c := N.centralList X.e
  have he : listGroup c = X.C := N.centralList_eq _ (X.central_bound hn)
  by_cases ht : N.contains X.a c
  · exact 0
  · have : (listGroup c).Normal := he.symm ▸ hC
    have h : X.A < listGroup c := lt_of_le_not_ge (X.layer.central.trans he.ge)
      (fun h => ht ((N.contains_iff _ _).mpr h))
    have hd := N.layerRows_spec_of_le X.a c h X.residual
    have hc := hd.2.2.1.trans he.le
    exact (center N X.a (N.layerRows X.a c) hd.2.2.2
      (X.layer.le.trans (Solvable.commuteWith_flip hc))).2

theorem fieldCost_bound [IsDomain (N.algebra X.A)] :
    fieldCost X hn ≤ centerUnits (Fintype.card P) := by
  have := N.algebra_commutes X.commutes
  simp only [fieldCost]
  split
  · exact Nat.zero_le _
  · apply (center_spec _ _ _ _ _).2.trans
    unfold centerUnits
    rw [Nat.card_eq_fintype_card]
    apply Nat.mul_le_mul_right
    rw [← Nat.card_eq_fintype_card]
    exact N.compact_length _

def centerCost : ℕ :=
  have := X.normalA
  N.inspectWith hn X.a X.commutes (fun _ => 0) (fun _ => fieldCost X hn)

theorem centerCost_bound :
    centerCost X hn ≤ centerUnits (Fintype.card P) := by
  have := X.normalA
  refine Frame.inspect_fits hn X.a X.commutes (fun _ => 0) (fun _ => fieldCost X hn)
    (fun k => k ≤ centerUnits (Fintype.card P)) (fun _ _ => Nat.zero_le _) ?_
  intro h
  exact fieldCost_bound X hn

end GI.FiniteAlgebra.ScalarProgram
