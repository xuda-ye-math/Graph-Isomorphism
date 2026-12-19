import GIReduce.Auxiliary.Normalization.Packet
import GITheory.Auxiliary.SingleExponential.Central.Induction

/-!
# Induction coordinates from ordered right cosets

Inverting the packet representatives gives a left transversal in
exactly the same order. The position of a translated representative
is characterized by a single subgroup test.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Normalization GI.Position.Batches

variable {G E F : Type} [Group G] [Group E] [Field F] {H : Subgroup G} {m : ℕ}

namespace Positions

variable (P : Packet H m)

abbrev I := Fin P.tails.length

abbrev representative (i : I P) := (P.tails.get i)⁻¹

abbrev point (i : I P) : G ⧸ H := QuotientGroup.mk (representative P i)

theorem onto : Function.Surjective (point P) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨r,hr,h⟩ := P.covers g⁻¹
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  exact ⟨i,(QuotientGroup.eq.mpr h).symm⟩

variable [Finite G]

theorem bijective : Function.Bijective (point P) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨onto P,le_antisymm ?_ (Fintype.card_le_of_surjective _ (onto P))⟩
  change Fintype.card (Fin P.tails.length) ≤ Fintype.card (G ⧸ H)
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
  exact P.count

abbrev order : I P ≃ G ⧸ H := Equiv.ofBijective _ (bijective P)

def act : G →* Equiv.Perm (I P) :=
  (order P).symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))

theorem translate (g : G) (i : I P) :
    point P (act P g i) = QuotientGroup.mk (g * representative P i) :=
  (order P).apply_symm_apply _

theorem destination (g : G) (i j : I P) :
    (representative P j)⁻¹ * g * representative P i ∈ H ↔ j = act P g i := by
  rw [mul_assoc,← QuotientGroup.eq,← translate P g i]
  exact (bijective P).1.eq_iff

variable (D : Extension F E G) (u : G → E) (hu : ∀ g, D.p (u g) = g)

include hu in
def transversal : Transversal D H where
  I := I P
  inhabited := Nonempty.map (order P).symm (by infer_instance)
  act := act P
  t i := u (representative P i)
  valid := by
    intro x i
    rw [map_mul,map_mul,map_inv,hu,hu]
    exact (destination P _ _ _).mpr rfl

end Positions
end GI.Auxiliary.SingleExponential.Central
