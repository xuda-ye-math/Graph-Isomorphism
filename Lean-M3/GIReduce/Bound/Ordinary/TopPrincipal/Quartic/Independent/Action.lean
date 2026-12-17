import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Frame
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Model

/-!
# The independent product on the selected label

On a moving position the actual independent letter acts in its input
frame. The decoder recovers precisely that value from the ambient
wreath element. On fixed factors we only use that each label is a line.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotOrbit.Full

open Equiv Module GI.FiniteAlgebra GI.Vector.Source.Atoms GI.Position.Batches.Mixed
open scoped TensorProduct

variable {S G K : Type} [Group G] [Group K] [Fintype S] [DecidableEq S]
    {π : G →* Perm S} {H : Subgroup G} (O : SlotOrbit (π.comp H.subtype))
    (B : O.Rep → Subgroup K) (w : (layout O B).ambient)
    (read : ∀ j, B j → Fix π (O.embed j))

variable {J F : Type} [Field F] {W : S ⊕ J → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H)
    (hπ : ∀ g x, M.π g (.inl x) = .inl (π g.val x))
    (L : TensorMotion F (fun x => W (.inl x)) G)
    (R : ∀ j, Normalized F (B j) (W (.inl (O.embed j))))
    (hm : ∀ (g : H) (v : ∀ i, W i) x, M.move g v (.inl x) =
      L.move g.val (fun k => v (.inl k)) x)
    (hr : ∀ j (a : B j), ∃ c : Fˣ, ∀ v,
      L.move (read j a).val v (O.embed j) = (c : F) • (R j).act a (v (O.embed j)))

open Join.Quartic (active index index_place)

abbrev onLabel := action M O Sum.inl hπ active (index S J) index_place B R

omit [Fintype S] [DecidableEq S] in
private theorem cast_frame (x : S) (j : O.Rep) (h : O.kind x = j) (v : W (.inl x)) :
    retype (fun k => W (.inl (O.embed k))) h (frame M O Sum.inl hπ _ x rfl v) =
      frame M O Sum.inl hπ _ x h v := by
  subst j
  rfl

include hm hr

theorem read_letter (x : S) :
    let D := onLabel O B M hπ R
    ∃ c : Fˣ, ∀ v : ∀ i, W i,
      frame M O Sum.inl hπ (O.kind x) x rfl
        (L.move (letter O B w read x) (fun s => v (.inl s)) x) =
      (c : F) • ((layout O B).smallMotion D.localAction).move w (D.read v)
        ((O.table empty B).slotEquiv.symm x) := by
  let D := onLabel O B M hπ R
  obtain ⟨c,hc⟩ := frame_letter O B w read M hπ L R hm hr x
  refine ⟨c,fun v => ?_⟩
  have h := (decode O B).image_read (fun _ => 1) R w x (D.read v)
  erw [decoded] at h
  rw [hc]
  apply congrArg (fun y => (c : F) • y)
  refine Eq.trans ?_ h.symm
  have hv := read_frame M O Sum.inl hπ active (index S J) index_place empty B R
    (fun _ _ => Normalized.trivial _ _ _) v (rowPerm O B w x)
  change _ = (R (O.kind x)).act (value O B w x)
    (retype (fun k => W (.inl (O.embed k))) (row_kind O B w x) _)
  apply congrArg ((R (O.kind x)).act (value O B w x))
  exact ((congrArg (retype (fun k => W (.inl (O.embed k))) (row_kind O B w x)) hv).trans
    (cast_frame O M hπ _ _ _ _)).symm

variable [Fintype J]

theorem factor_rows (f : ∀ i, W ((route O B w read |>.extend J).source i) ≃ₗ[F] W i)
    (hf : ∀ (v : ∀ i, W i) x,
      f (.inl x) (v (.inl (rowPerm O B w x))) =
      L.move (letter O B w read x) (fun s => v (.inl s)) x)
    (line : ∀ i, ¬active i → W i ≃ₗ[F] F) :
    ∃ c : Fˣ, ∀ v, permute F W _ f v =
      (c : F) • (onLabel O B M hπ R).extension.operator w v := by
  let D := onLabel O B M hπ R
  apply D.factor (fun i => ¬active i) line (fun _ h => h) w _ f
  refine ⟨?_,?_,fun _ hx h => (h hx).elim⟩
  · rintro (x|j) h
    · exact (h trivial).elim
    exact h
  rintro ⟨x|j,hx⟩
  · obtain ⟨c,hc⟩ := read_letter O B w read M hπ L R hm hr x
    refine ⟨c,fun v => ?_⟩
    change frame M O Sum.inl hπ (O.kind x) x rfl
      (f (.inl x) (v (.inl (rowPerm O B w x)))) = _
    rw [hf]
    exact hc v
  exact False.elim hx

end GI.Vector.Coordinates.SlotOrbit.Full

