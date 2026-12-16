import Isomorphism.First.Quartic.LowerOps.Wire
import Isomorphism.Quartic.Graph.Lower.Parse

/-!
# Advancing a parsed lower call

Both continuations consume exactly one endpoint. The header, adjusted
packet and remaining endpoints are shared between the parent packet
and every conjugation trial. The tag for the empty suffix is computed
by the same routine.
-/

namespace GI.Quartic.Table.Lower.Parsed

open GI.Tables GI.Tables.Fixed GI.RAM GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Quartic.LowerOps (Data)
open GI.Graph.FirstPlans.Frame.Layers (adjustOutput packet)
open GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps (job)

variable {r : Rates} {H : Header r} {α : Type} {Γ : Context α}
    {j : α → Case r} {B U : ∀ i, Node (j i).image} {xs : ∀ i, (j i).Path}
    {n : α → ℕ} {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}
    (p : Parsed Γ H j B (fun i => visible (U i) :: xs i) ρ c)

include p

theorem tail :
    Word Γ (fun i => (j i).endpoints (U i) (xs i)) := by
  let C := fun i => (Codec.permutation (j i).image.b).list
  let path := fun i => visible (U i) :: xs i
  let w := fun i => (path i).flatMap (C i).put
  have len : Num Γ (fun i => (path i).length + 1) :=
    p.endpoints.headField.congr (fun _ => field_zero _ _)
  have count : Num Γ (fun i => (path i).length) :=
    (len.sub (Num.const Γ 1)).congr (fun _ => Nat.add_sub_cancel _ _)
  have both : Word Γ (fun i => (C i).put (visible (B i)) ++ w i) :=
    (p.endpoints.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)
  have rest : Word Γ w := (First.Affine.Upper.skip_word p.size both).congr
    (fun _ => First.Affine.Upper.skips _ _ _)
  exact count.put.append rest

theorem next {m : α → ℕ} (σ : ∀ i, (j i).Action (m i)) (w : ∀ i, (j i).Grid (m i))
    (hw : Word Γ (fun i => (packet (j i).x.scope.base (σ i) (w i)).encode)) :
    Word Γ (fun i => (j i).input H (U i) (xs i) (σ i) (w i)) :=
  payload_word (B := U) (xs := xs) (ρ := σ) (c := w)
    p.header p.scale p.size p.tail p.adjusted hw

variable (h : ∀ i, ChiefStep (B i).group (U i).group)
    (hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14)

local notation "J" => fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)

theorem data : Data Γ J :=
  Graph.FirstPlans.Frame.Layers.Quartic.LowerOps.data j B U h hn ρ c xs
    p.scale p.size p.endpoints p.adjusted p.table

theorem parent (w : ∀ i, (j i).Grid (J i).p.count)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (j i).input H (U i) (xs i) (J i).p.action (w i)) :=
  p.next (fun i => (J i).p.action) w
    (Graph.FirstPlans.Frame.Layers.Quartic.LowerOps.parent_packet (p.data h hn) w hw)

theorem conj (w : ∀ i, (j i).Grid (J i).reps.length)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (j i).input H (U i) (xs i) (J i).conj (w i)) :=
  p.next (fun i => (J i).conj) w
    (Graph.FirstPlans.Frame.Layers.Quartic.LowerOps.conj_packet (p.data h hn) w hw)

end GI.Quartic.Table.Lower.Parsed
