import GIReduce.Auxiliary.Normalization.Inspect

/-!
# Deleting repeated simple projections

Compute kernel containment on generators. Two distinct occurrences
with the same kernel carry only one independent simple factor. The
remaining coordinate detects everything detected by the deleted one.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ}

namespace Path

variable (x : Path π s) (D : Data π) (u v : Focus x.frame)

def focus (c : Cell X) (h : c ∈ x.frame.cells) : Focus x.frame :=
  ⟨c,x.frame.cells.erase c,List.perm_cons_erase h⟩

def test := (x.kernel D u).all fun g => decide (v.action g = 1)

theorem test_iff : x.test D u v ↔ u.action.ker ≤ v.action.ker := by
  conv => rhs; lhs; rw [← x.kernel_eq D u]
  simp only [test,List.all_eq_true,decide_eq_true_eq,listGroup,Subgroup.closure_le]
  rfl

def pair (c d : {c // c ∈ x.frame.cells}) :=
  let a := x.focus c.val c.property
  let b := x.focus d.val d.property
  decide (c.val ≠ d.val) && x.test D a b && x.test D b a

theorem pair_iff (c d : {c // c ∈ x.frame.cells}) :
    x.pair D c d ↔ c.val ≠ d.val ∧
      (∀ g ∈ x.frame.K, c.val.Fixed π g ↔ d.val.Fixed π g) := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq,test_iff,and_assoc]
  constructor
  · rintro ⟨h,hl,hr⟩
    refine ⟨h,fun g hg => ?_⟩
    rw [← c.val.perm_one (x.frame.valid _ c.property).stable ⟨g,hg⟩,
      ← d.val.perm_one (x.frame.valid _ d.property).stable ⟨g,hg⟩]
    exact ⟨fun e => hl (show (⟨g,hg⟩ : x.frame.K) ∈
      (x.focus c.val c.property).action.ker from e),fun e => hr (show (⟨g,hg⟩ : x.frame.K) ∈
        (x.focus d.val d.property).action.ker from e)⟩
  · rintro ⟨h,e⟩
    have same (g : x.frame.K) : g ∈ (x.focus c.val c.property).action.ker ↔
        g ∈ (x.focus d.val d.property).action.ker := by
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
      exact (c.val.perm_one (x.frame.valid _ c.property).stable g).trans
        ((e g.val g.property).trans (d.val.perm_one (x.frame.valid _ d.property).stable g).symm)
    exact ⟨h,fun g => (same g).mp,fun g => (same g).mpr⟩

def pairs := x.frame.cells.attach.product x.frame.cells.attach

def separate : Witness x.frame ⊕ PLift x.frame.Separate :=
  match h : x.pairs.find? (Function.uncurry (x.pair D)) with
  | some (c,d) =>
    have hit := List.find?_some h
    have hp := (x.pair_iff D c d).mp hit
    have hm := (List.mem_erase_of_ne hp.1.symm).mpr d.property
    .inl ((x.focus c.val c.property).trim (fun g hg hf => (hp.2 g hg).mpr (hf d.val hm)))
  | none =>
    .inr ⟨by
      intro c hc d hd he
      by_contra hn
      have hm : (⟨c,hc⟩,⟨d,hd⟩) ∈ x.pairs :=
        List.mem_product.mpr ⟨List.mem_attach _ _,List.mem_attach _ _⟩
      exact List.find?_eq_none.mp h _ hm ((x.pair_iff D _ _).mpr ⟨hn,he⟩)⟩

end Path

end GI.Auxiliary.Normalization
