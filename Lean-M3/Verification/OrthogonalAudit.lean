import GITheory.Group.Orthogonal.Projective

/-!
# Audit of nonsingular quadratic spaces

Test the ordinary derived group modulo its center in arbitrary
faithful permutation actions. Check separately that the quadratic
radical condition accepts an odd dimensional example in characteristic
two whose polar bilinear form has nonzero kernel.
-/

namespace GI.Verification.OrthogonalAudit

open QuadraticMap

universe v
variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
  {X : Type*} [Finite X]

abbrev POmega (Q : QuadraticForm F V) :=
  Orthogonal.omegaGroup Q ⧸ Subgroup.center (Orthogonal.omegaGroup Q)

theorem action (Q : QuadraticForm F V) (hQ : Q.radical = ⊥) (hn : 3 ≤ Module.finrank F V)
    [IsSimpleGroup (POmega Q)] (p : POmega Q →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card F ≤ 2 * Nat.card X ∧
      Nat.card (MulAut (POmega Q)) ≤ (Scales.mk (Nat.card X)).P ^ 17408 ∧
      (Nat.card (POmega Q) ≤ Nat.card X ^ 128 ∨
        Simple.PairedLinear.{v,v} (POmega Q) 4) := by
  let _ : Finite (POmega Q) := Finite.of_injective _ hp
  have hh : Simple.ProjectiveOrthogonal.{v,v} (POmega Q) :=
    ⟨F,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      Q,hQ,hn,⟨MulEquiv.refl _⟩⟩
  let w := (Finite.equivFin X).permCongrHom
  have hd : EmbedsSym (Nat.card X) (POmega Q) :=
    ⟨w.toMonoidHom.comp p,w.injective.comp hp⟩
  let q := QuotientGroup.mk' (Subgroup.center (Orthogonal.omegaGroup Q))
  exact ⟨Orthogonal.field_size hQ hn le_rfl q (QuotientGroup.mk'_surjective _)
    (fun x hx => (QuotientGroup.eq_one_iff x).mp hx) hd,hh.small_aut hd,hh.alternative hd⟩

abbrev K := ZMod 2
abbrev W := (K × K) × K

noncomputable def exampleForm : QuadraticForm K W :=
  let x : W →ₗ[K] K := (LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _)
  let y : W →ₗ[K] K := (LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _)
  let z : W →ₗ[K] K := LinearMap.snd _ _ _
  linMulLin x y + linMulLin z z

theorem value (x : W) : exampleForm x = x.1.1*x.1.2 + x.2*x.2 := rfl

theorem characteristic_two :
    exampleForm.radical = ⊥ ∧ exampleForm.polarBilin.ker ≠ ⊥ ∧
      Nonempty (Orthogonal.Plane exampleForm) := by
  have hr : exampleForm.radical = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨⟨x,y⟩,z⟩ h
    obtain ⟨hx,hm⟩ := mem_radical_iff'.mp h
    have ha := hm ((0,1),0)
    have hb := hm ((1,0),0)
    simp [value,Prod.mk_add_mk] at hx ha hb
    have hu : x = 0 := by linear_combination ha - hx
    have hv : y = 0 := by linear_combination hb - hx
    simp [hu,hv] at hx
    simp [hu,hv,hx]
  have hp : exampleForm.polarBilin.ker ≠ ⊥ := by
    intro he
    have hm : ((0,0),1) ∈ exampleForm.polarBilin.ker := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      rw [polarBilin_apply_apply,polar,LinearMap.zero_apply]
      simp only [value,Prod.fst_add,Prod.snd_add,zero_add]
      have h₂ : (2 : K) = 0 := by decide
      ring_nf
      simp [h₂]
    rw [he,Submodule.mem_bot] at hm
    simp at hm
  exact ⟨hr,hp,Orthogonal.plane hr (by
    simp [W,Module.finrank_prod,Module.finrank_self])⟩

end GI.Verification.OrthogonalAudit

#print axioms GI.Verification.OrthogonalAudit.action
#print axioms GI.Verification.OrthogonalAudit.characteristic_two
#print axioms GI.Orthogonal.paired
