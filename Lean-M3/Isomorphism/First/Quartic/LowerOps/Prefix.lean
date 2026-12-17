import Isomorphism.First.Quartic.LowerOps.Next

/-!
# Recursive call prefixes

The child prefix ends immediately before the first row length.
It is available before the individual grid entries have returned.
-/

namespace GI.Quartic.Table.Lower

open GI.Tables GI.Tables.Fixed GI.RAM GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Affine.Control
open GI.Graph.FirstPlans.Frame.Layers (adjustOutput header)
open GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps (job)

variable {r : Rates}

namespace Case

variable (j : Case r) (H : Header r) (B : Node j.image) (xs : j.Path)
    {m : ℕ} (σ : j.Action m)

def childPrefix :=
  let start := header j.x.scope.base σ ++ Codec.nat.put m
  match xs with
  | [] => upper (H.framed j.hd j.x ++ start)
  | y :: ys => lower (H.framed j.hd j.x ++ (Codec.nat.put j.N ++
      (Codec.nat.put j.image.b ++ (j.endpoints B (y :: ys) ++ (Driver.frame (adjustOutput j.x) ++
        start)))))

theorem childPrefix_eq (c : j.Grid m) :
    j.childPrefix H B xs σ ++ ImposeBlock.output j c = j.input H B xs σ c := by
  have he : (header j.x.scope.base σ ++ Codec.nat.put m) ++ ImposeBlock.output j c =
      (Graph.FirstPlans.Frame.Layers.packet j.x.scope.base σ c).encode :=
    Graph.FirstPlans.Frame.Layers.Traversal.packet_eq j.x.scope.base σ c
  cases xs <;> simp only [childPrefix,input,layer,Header.input,upper,lower,tag,
    List.cons_append,List.append_assoc] <;> rw [← he,List.append_assoc]

end Case

namespace Parsed

variable {H : Header r} {α : Type} {Γ : Context α}
    {j : α → Case r} {B U : ∀ i, Node (j i).image} {xs : ∀ i, (j i).Path}
    {n : α → ℕ} {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}
    (p : Parsed Γ H j B (fun i => visible (U i) :: xs i) ρ c)

include p

theorem childPrefix {m : α → ℕ} (σ : ∀ i, (j i).Action (m i))
    (hh : Word Γ (fun i => Graph.FirstPlans.Frame.Layers.header (j i).x.scope.base (σ i))) (hm : Num Γ m) :
    Word Γ (fun i => (j i).childPrefix H (U i) (xs i) (σ i)) := by
  have start := hh.append hm.put
  have base := p.header.append start
  have step := p.header.append (p.scale.put.append (p.size.put.append
    (p.tail.append ((RAM.Quartic.Aligned.Common.Fields.frame_word p.adjusted).append start))))
  have count : Num Γ (fun i => (xs i).length + 1) :=
    p.tail.headField.congr (fun _ => field_zero _ _)
  refine (Word.iteEq count (Num.const _ 1) (tagged_word base true false)
    (tagged_word step true true)).congr ?_
  intro i
  cases xs i with
  | nil => rfl
  | cons y ys => rw [ite_eq_right (by rw [List.length_cons]; omega)]; rfl

variable (h : ∀ i, ChiefStep (B i).group (U i).group)
    (hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14)

local notation "J" => fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)

theorem parentPrefix :
    Word Γ (fun i => (j i).childPrefix H (U i) (xs i) (J i).p.action) :=
  p.childPrefix (fun i => (J i).p.action) (p.data h hn).parentHeader (p.data h hn).parents

theorem conjPrefix :
    Word Γ (fun i => (j i).childPrefix H (U i) (xs i) (J i).conj) :=
  p.childPrefix (fun i => (J i).conj) (p.data h hn).conjHeader (p.data h hn).count

end Parsed

end GI.Quartic.Table.Lower
