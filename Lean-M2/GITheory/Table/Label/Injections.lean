import GITheory.Table.Label.Intermediate

/-!
# Labels as sets of injections

Restriction to D gives a set of embeddings, one for each element of
the labeling subgroup. Equality of these sets is exactly equality of
right cosets for the subgroup generated with the pointwise stabilizer
of D. Postcomposition is multiplication on the right. The statement
also holds for a surjection onto a separate permutation image.
-/

namespace GI.Tables.Label

variable {H P : Type} [Group H] [Group P] {n : ℕ}
    (ρ : RightAction H (Fin n)) (D : Finset (Fin n)) (U : Subgroup H)

def restrict (x : H) : D ↪ Fin n :=
  ⟨fun i => ρ.act i x, fun _ _ h => Subtype.ext ((ρ.actEquiv x).injective h)⟩

def injections (x : H) : Set (D ↪ Fin n) := {z | ∃ a ∈ U, restrict ρ D (a * x) = z}

def post (g : H) (z : D ↪ Fin n) := z.trans (ρ.actEquiv g).toEmbedding

def restriction := ρ.atPoints D ⊔ U

theorem post_restrict (x g : H) : post ρ D g (restrict ρ D x) = restrict ρ D (x * g) :=
  Function.Embedding.ext fun i => (ρ.act_mul i x g).symm

theorem post_injections (x g : H) :
    post ρ D g '' injections ρ D U x = injections ρ D U (x * g) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,by rw [post_restrict,mul_assoc]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,by rw [post_restrict,mul_assoc]⟩

theorem restrict_eq (x y : H) :
    restrict ρ D x = restrict ρ D y ↔ Same (ρ.atPoints D) x y := by
  rw [Same,ρ.mem_atPoints]
  simp only [ρ.act_mul,ρ.act_eq_iff _ _ y⁻¹,inv_inv]
  exact ⟨fun h i hi => (DFunLike.congr_fun h ⟨i,hi⟩).symm,
    fun h => Function.Embedding.ext fun i => (h _ i.property).symm⟩

variable {ρ D U} (h : Preserves ρ U D)

include h

theorem restrict_mem (x y : H) :
    restrict ρ D x ∈ injections ρ D U y ↔ Same (restriction ρ D U) x y := by
  constructor
  · rintro ⟨a,ha,he⟩
    have ht := (restrict_eq ρ D x (a * y)).mp he.symm
    have hz := (restriction ρ D U).mul_mem (Subgroup.mem_sup_left ht) (Subgroup.mem_sup_right ha)
    simpa only [Same,mul_inv_rev,← mul_assoc,inv_mul_cancel_right] using hz
  · intro hs
    change x * y⁻¹ ∈ (↑(ρ.atPoints D ⊔ U) : Set H) at hs
    rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ h.normalizes] at hs
    obtain ⟨t,ht,a,ha,he⟩ := hs
    refine ⟨a,ha,((restrict_eq ρ D _ _).mpr ?_).symm⟩
    rw [Same,mul_inv_rev,← mul_assoc,← he,mul_inv_cancel_right]
    exact ht

theorem injections_subset {x y : H} (hs : Same (restriction ρ D U) x y) :
    injections ρ D U x ⊆ injections ρ D U y := by
  rintro _ ⟨a,ha,rfl⟩
  apply (restrict_mem h _ _).mpr
  rw [Same,mul_assoc]
  exact (restriction ρ D U).mul_mem (Subgroup.mem_sup_right ha) hs

theorem injections_eq (x y : H) :
    injections ρ D U x = injections ρ D U y ↔ Same (restriction ρ D U) x y := by
  constructor
  · intro he
    apply (restrict_mem h _ _).mp
    rw [← he]
    exact ⟨1,U.one_mem,by rw [one_mul]⟩
  exact fun hs => Set.Subset.antisymm (injections_subset h hs) (injections_subset h hs.symm)

theorem transporter_iff (x y g : H) :
    post ρ D g '' injections ρ D U x = injections ρ D U y ↔ Same (restriction ρ D U) (x * g) y := by
  rw [post_injections,injections_eq h]

omit h in
theorem comap_injections (π : H →* P) (hs : Function.Surjective π) (τ : RightAction P (Fin n))
    (D : Finset (Fin n)) (V : Subgroup P) (x : H) :
    injections (τ.comap π) D (V.comap π) x = injections τ D V (π x) := by
  have he (a : H) : restrict (τ.comap π) D (a * x) = restrict τ D (π a * π x) := by
    rw [← map_mul]
    rfl
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨π a,ha,(he a).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,rfl⟩ := hs b
    exact ⟨a,hb,he a⟩

end GI.Tables.Label
