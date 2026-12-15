import GIMachine.First.Quartic.LowerOps.Data
import GIMachine.First.Joint.Lift.Generators
import GIMachine.First.Affine.Upper.Split
import Isomorphism.Quartic.Graph.Lower.Series

/-!
# Reading a chief job from a lower-series call

The original adjusted packet supplies pairs for the image projection.
The current packet supplies pairs for the moving row action. They share
the same ordered faithful generators. Only the two leading endpoint
lists are used to generate the two full preimages.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps

open GI.Tables GI.Tables.Fixed GI.Quartic.Table.Lower
open GI.RAM GI.RAM.First GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Affine.Transversal (Job)
open GI.RAM.First.Quartic.LowerOps (Data)

variable {r : Rates}

abbrev imageProjection (j : Case r) : Projection j.d j.w.p j.image.b j.x.acting j.image.P :=
  j.proj

abbrev job (j : Case r) (B U : Node j.image) (h : ChiefStep B.group U.group)
    (hn : Nat.card U.group ≤ j.t.measure j.R ^ 14)
    {n : ℕ} (ρ : j.Action n) (c : j.Grid n) : Job where
  G := j.w.baseGroup
  H := j.x.acting
  d := j.d
  s := j.w.p
  n := n
  R := j.extended
  S := j.scope
  B := B.group.comap (imageProjection j).project
  U := U.group.comap (imageProjection j).project
  A := (imageProjection j).factor (B.factor U h)
  ρ := ρ
  c := c
  bound := (16 + j.N) ^ 14
  cap := by
    rw [Factor.count, Pull.order (imageProjection j).project (imageProjection j).onto, ← B.width_exact U h.strict.le]
    exact (B.width_le_card U h.strict.le).trans (hn.trans (Nat.pow_le_pow_left j.bound 14))

variable {α : Type} {Γ : Context α}

private theorem power {n : α → ℕ} (h : Num Γ n) (e : ℕ) :
    Num Γ (fun i => n i ^ e) := by
  induction e with
  | zero => exact (Num.const Γ 1).congr (fun _ => (pow_zero _).symm)
  | succ e ih => exact (ih.mul h).congr (fun _ => (pow_succ _ _).symm)

theorem endpoints {n : α → ℕ} (hn : Num Γ n)
    (x y : ∀ i, List (GI.Faithful.Perm (n i)))
    (l : ∀ i, List (List (GI.Faithful.Perm (n i))))
    (hw : Word Γ (fun i => (Codec.permutation (n i)).list.list.put (x i :: y i :: l i))) :
    Image.PermList Γ x ∧ Image.PermList Γ y := by
  let c := fun i => (Codec.permutation (n i)).list
  let w := fun i => (l i).flatMap (c i).put
  have h₁ : Word Γ (fun i => (c i).put (x i) ++ ((c i).put (y i) ++ w i)) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have h₂ : Word Γ (fun i => (c i).put (y i) ++ w i) :=
    (Affine.Upper.skip_word hn h₁).congr (fun _ => Affine.Upper.skips _ _ _)
  have h₃ : Word Γ w :=
    (Affine.Upper.skip_word hn h₂).congr (fun _ => Affine.Upper.skips _ _ _)
  exact ⟨(Restrict.before_word h₁ h₂).congr (fun _ => Restrict.before_append _ _),
    (Restrict.before_word h₂ h₃).congr (fun _ => Restrict.before_append _ _)⟩

theorem data (j : α → Case r)
    (B U : ∀ i, Node (j i).image) (h : ∀ i, ChiefStep (B i).group (U i).group)
    (hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14)
    {n : α → ℕ} (ρ : ∀ i, (j i).Action (n i)) (c : ∀ i, (j i).Grid (n i))
    (xs : ∀ i, (j i).Path)
    (hN : Num Γ (fun i => (j i).N)) (hb : Num Γ (fun i => (j i).image.b))
    (he : Word Γ (fun i => (j i).endpoints (B i) (visible (U i) :: xs i)))
    (hx : Word Γ (fun i => adjustOutput (j i).x))
    (hw : Word Γ (fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode)) :
    Data Γ (fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)) := by
  let t := fun i => packet (j i).x.scope.base (ρ i) (c i)
  let t₀ := fun i => packet (j i).x.scope.base (j i).x.action (j i).x.restricted
  have hs : Num Γ (fun i => (j i).w.p) := Restrict.degree_num (t := t) hw
  have hr : Num Γ n := Restrict.rows_num (t := t) hw
  have projection := Restrict.columns_word (t := t₀) hx
  have ambient := Restrict.columns_word (t := t) hw
  obtain ⟨low,high⟩ := endpoints hb (fun i => visible (B i)) (fun i => visible (U i)) xs he
  exact ⟨⟨hs, hr, power ((Num.const Γ 16).add hN) 14,
    Joint.Lift.generators_word (fun i => imageProjection (j i)) ρ (fun i => (B i).gens)
      hs hb hr projection ambient low,
    Joint.Lift.generators_word (fun i => imageProjection (j i)) ρ (fun i => (U i).gens)
      hs hb hr projection ambient high,
    ambient⟩, Restrict.matrix_word (t := t) hw⟩

end GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps
