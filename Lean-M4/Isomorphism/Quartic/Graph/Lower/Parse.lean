import Isomorphism.Quartic.Graph.Lower.Series
import GIMachine.First.Affine.Upper.Split
import GIMachine.Quartic.Aligned.Common.Fields

/-!
# Parsing a lower call

The current row packet is the final suffix. The endpoint count and
the two frame lengths give every preceding boundary without consulting
any proof of membership in a subgroup.
-/

namespace GI.Quartic.Table.Lower

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.Quartic.Aligned.Common GI.Graph.FirstPlans.Frame.Layers
open GI.Tables GI.Tables.Fixed

variable {r : Rates} {H : Header r}
    {α : Type} {Γ : Context α} {j : α → Case r}
    {B : ∀ i, Node (j i).image} {xs : ∀ i, (j i).Path}
    {n : α → ℕ} {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}

structure Parsed (Γ : Context α) (H : Header r) (j : α → Case r)
    (B : ∀ i, Node (j i).image) (xs : ∀ i, (j i).Path)
    {n : α → ℕ} (ρ : ∀ i, (j i).Action (n i)) (c : ∀ i, (j i).Grid (n i)) : Prop where
  header : Word Γ (fun i => H.framed (j i).hd (j i).x)
  scale : Num Γ (fun i => (j i).N)
  size : Num Γ (fun i => (j i).image.b)
  endpoints : Word Γ (fun i => (j i).endpoints (B i) (xs i))
  adjusted : Word Γ (fun i => adjustOutput (j i).x)
  table : Word Γ (fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode)

theorem parse (hw : Word Γ (fun i => (j i).layer H (B i) (xs i) (ρ i) (c i))) :
    Parsed Γ H j B xs ρ c := by
  let t := fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode
  let a := fun i => adjustOutput (j i).x
  let rest := fun i => Driver.frame (a i) ++ t i
  let nodes := fun i => (j i).endpoints (B i) (xs i)
  let p := fun i => Codec.nat.put (j i).image.b ++ (nodes i ++ rest i)
  let q := fun i => Codec.nat.put (j i).N ++ p i
  have hf : Word Γ (fun i => Driver.frame (H.word (j i).hd (j i).x) ++ q i) :=
    hw.congr fun _ => by rw [Driver.frame_word]; rfl
  obtain ⟨hdr, hq⟩ := Fields.split hf
  have hp : Word Γ p := (hq.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hb : Num Γ (fun i => (j i).image.b) := hp.headField.congr (fun _ => field_zero _ _)
  have both : Word Γ (fun i => nodes i ++ rest i) :=
    (hp.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hr := Upper.after_markers (fun i => visible (B i) :: xs i) hb (w := rest) both
  obtain ⟨ha, ht⟩ := Fields.split (w := a) (tail := t) hr
  exact ⟨hdr.length.put.append hdr, hq.headField.congr (fun _ => field_zero _ _), hb,
    (Restrict.before_word both hr).congr (fun _ => Restrict.before_append _ _), ha, ht⟩

theorem tagged_word {v : α → Bits} (hw : Word Γ v) (a b : Bool) :
    Word Γ (fun i => Control.tag a b (v i)) :=
  (Word.bit _ true).append ((Word.bit _ a).append ((Word.bit _ b).append hw))

theorem payload_word (hdr : Word Γ (fun i => H.framed (j i).hd (j i).x))
    (scale : Num Γ (fun i => (j i).N)) (size : Num Γ (fun i => (j i).image.b))
    (ends : Word Γ (fun i => (j i).endpoints (B i) (xs i)))
    (adj : Word Γ (fun i => adjustOutput (j i).x))
    (table : Word Γ (fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode)) :
    Word Γ (fun i => (j i).input H (B i) (xs i) (ρ i) (c i)) := by
  have h₁ : Word Γ (fun i => H.input (j i).hd (j i).x (ρ i) (c i)) := hdr.append table
  have h₂ : Word Γ (fun i => (j i).layer H (B i) (xs i) (ρ i) (c i)) :=
    hdr.append (scale.put.append (size.put.append (ends.append
      ((Fields.frame_word adj).append table))))
  have count : Num Γ (fun i => (xs i).length + 1) := ends.headField.congr fun i => by
    rw [Case.endpoints, Codec.list]
    exact field_zero _ _
  refine (Word.iteEq count (Num.const _ 1) (tagged_word h₁ true false)
    (tagged_word h₂ true true)).congr ?_
  intro i
  cases xs i with
  | nil => rfl
  | cons y ys => rw [ite_eq_right (by rw [List.length_cons]; omega)]; rfl

end GI.Quartic.Table.Lower
