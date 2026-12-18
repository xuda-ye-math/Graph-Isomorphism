import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Letter

/-!
# Comparing independent letters in a representative's frame

The transporters belong to the label stabilizer H. The local realizers
are allowed to lie in the larger group G. Their comparison uses the
action on all moving factors, which is available before imposing the
label condition.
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

include hm in
omit [Fintype S] [DecidableEq S] in
theorem active_frame (x : S) (j : O.Rep) (hx : O.kind x = j)
    (v : ∀ x, W (.inl x)) :
    frame M O Sum.inl hπ j x hx (L.move (O.transport x).val v x) = v (O.embed j) := by
  have h := frame_apply M O Sum.inl hπ j x hx (Join.expand W v)
  rw [hm] at h
  exact h

include hm hr in
theorem frame_letter (x : S) :
    ∃ c : Fˣ, ∀ v, frame M O Sum.inl hπ (O.kind x) x rfl
      (L.move (letter O B w read x) v x) =
        (c : F) • (R (O.kind x)).act (value O B w x)
          (frame M O Sum.inl hπ _ (rowPerm O B w x) (row_kind O B w x)
            (v (rowPerm O B w x))) := by
  obtain ⟨a,ha⟩ := L.move_mul (O.transport (rowPerm O B w x)).val (letter O B w read x) x
  obtain ⟨b,hb⟩ := L.move_mul (read (O.kind x) (value O B w x)).val (O.transport x).val x
  obtain ⟨c,hc⟩ := hr (O.kind x) (value O B w x)
  rw [letter_rep O B w read x] at ha
  refine ⟨a⁻¹*(b*c),fun v => ?_⟩
  obtain ⟨v,rfl⟩ := L.move_surjective (O.transport (rowPerm O B w x)).val v
  have hw := congrArg (frame M O Sum.inl hπ (O.kind x) x rfl) ((ha v).symm.trans (hb v))
  rw [map_smul,map_smul,active_frame O M hπ L hm,hc] at hw
  rw [active_frame O M hπ L hm,Units.val_mul,Units.val_mul,mul_smul,mul_smul,← hw,
    ← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end GI.Vector.Coordinates.SlotOrbit.Full

