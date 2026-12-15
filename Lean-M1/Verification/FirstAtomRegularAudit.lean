import GIMachine.First.Atom.Probe.Regular.Elements
import GIMachine.First.Atom.Probe.Regular.Find

/-!
# Independent checks of bounded subgroup search and regular selection

Compare the scan against the domain order for arbitrary lists, including
the zero cap. Check the exact counted words of the service enumeration
and the final probe when the centralizer list is supplied.
-/

noncomputable section

namespace GI.Verification.FirstAtomRegular

open GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.First.Atom.Probe.Regular
open GI.RAM.Formula

theorem threshold (v : View) (s : List v.G) (c : ℕ) :
    (Scan.state ((s.map v.act).map fun p => (p,p)) c c).isSome = true ↔ v.D.order s ≤ c := by
  rw [v.D.order_eq]
  exact state_iff _ v.faithful _ _

theorem zero (v : View) (s : List v.G) : 0 < v.D.order s := by
  apply Nat.lt_of_not_ge
  intro h
  exact Bool.false_ne_true ((threshold v s 0).mpr h)

theorem omit_identity (v : View) (s : List v.G) (g : v.G) (t : List v.G)
    (hg : g ≠ 1) (hc : v.D.order (v.D.normal s [g]) ≤ Fintype.card v.X) :
    ((1 :: g :: t).find? fun z => decide (z ≠ 1 ∧
      v.D.order (v.D.normal s [z]) ≤ Fintype.card v.X)) = some g := by
  simp [hg, hc]

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)

theorem enumeration (c : α → ℕ) (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hc : Num Γ c) (h : ∀ a, (v a).D.order (s a) ≤ c a) :
    Word Γ (fun a => (Codec.permutation (v a).n).list.put
      ((Sift.stages (Service.right (v a).G) 1 (s a) (c a)).map (v a).act)) := by
  exact elements v s c hn hs hc (fun a => by rw [← (v a).D.order_eq]; exact h a)

theorem selected (x y : ∀ a, (v a).X) (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (ht : Image.PermList Γ (fun a =>
      ((v a).D.centralList (s a) (x a) (y a)).map (v a).act)) :
    Word Γ (fun a => (Codec.permutation (v a).n).list.put
      (((v a).D.probe (s a) (x a) (y a)).toList.map (v a).act)) :=
  Probe.Regular.find v s (fun a => (v a).D.centralList (s a) (x a) (y a)) hn hs ht

#print axioms stage_bound
#print axioms list_iff
#print axioms state_iff
#print axioms columns_word
#print axioms tag_num
#print axioms order_le
#print axioms Probe.Regular.test
#print axioms Probe.Regular.find
#print axioms prune_eq
#print axioms Probe.Regular.next
#print axioms rows_bound
#print axioms rows_word
#print axioms elements
#print axioms threshold
#print axioms zero
#print axioms omit_identity
#print axioms enumeration
#print axioms selected

end GI.Verification.FirstAtomRegular
