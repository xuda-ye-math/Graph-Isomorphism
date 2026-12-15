import GITheory.FPT.Scale
import GITheory.Vector.Source.Transitive.Classified

/-!
# Independent transitive source checks

Use coset counts for the minimum, concrete permutation subgroups for
the exact bounds and coordinatewise lifting for simultaneous surjectivity.
The final tests expand the classification premise to the three model
families and use no separate hypothesis on outer automorphisms.
-/

namespace GI.Verification.TransitiveSourceAudit

open GI.Simple GI.Vector.Source

noncomputable abbrev ν (S : Type) [Group S] :=
  sInf {n : ℕ | ∃ K : Subgroup S, K ≠ ⊤ ∧ Nat.card (S ⧸ K) = n}

theorem minimum (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (d : ℕ) :
    (∃ f : S →* Equiv.Perm (Fin d), Function.Injective f) ↔ ν S ≤ d :=
  embedsSym_iff_minIndex_le

local instance {S : Type} [Group S] : (MulAut.conj (G := S)).range.Normal :=
  inner_normal S

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

theorem one_orbit
    (outer : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      Group.IsSolvable (MulAut S ⧸ (MulAut.conj (G := S)).range))
    (R : Subgroup (Equiv.Perm X)) (ht : ∀ x y, ∃ g ∈ R, g x = y)
    (f : R →* ∀ i, T i) (hf : ∀ t : ∀ i, T i, ∃ g, ∀ i, f g i = t i) :
    ∏ i, ν (T i) ≤ Nat.card X ^ 2 := by
  apply transitive outer R.subtype R.subtype_injective _ f
  · intro t
    obtain ⟨g,hg⟩ := hf t
    exact ⟨g,funext hg⟩
  intro x y
  obtain ⟨g,hg,he⟩ := ht x y
  exact ⟨⟨g,hg⟩,he⟩

theorem subdirect (outer : OuterSolvable.{0})
    (R : Subgroup (Equiv.Perm X × Equiv.Perm Y))
    (ht₁ : ∀ x y, ∃ g : R, g.val.1 x = y) (ht₂ : ∀ x y, ∃ g : R, g.val.2 x = y)
    (f : R →* ∀ i, T i) (hf : ∀ t : ∀ i, T i, ∃ g, ∀ i, f g i = t i) :
    ∏ i, ν (T i) ≤ Nat.card X ^ 2 * Nat.card Y ^ 2 := by
  let p := (MonoidHom.fst _ _).comp R.subtype
  let q := (MonoidHom.snd _ _).comp R.subtype
  apply two_transitive outer p q ht₁ ht₂ f
  · intro t
    obtain ⟨g,hg⟩ := hf t
    exact ⟨g,funext hg⟩
  intro g hg
  have he : g = 1 := Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp hg.1)
    (MonoidHom.mem_ker.mp hg.2))
  exact he.symm ▸ f.ker.one_mem

variable (main : GI.CFSG)
    {G : Type*} [Group G]

include main in
theorem classified (R : Subgroup (Equiv.Perm X)) (ht : ∀ x y, ∃ g : R, g.val x = y)
    (f : R →* ∀ i, T i) (hf : Function.Surjective f) :
    ∏ i, ν (T i) ≤ Nat.card X ^ (2 * GI.CFSG.Scale.outerPower) :=
  transitive_classified main R.subtype R.subtype_injective ht f hf

include main in
theorem classified_image (π : G →* Equiv.Perm X) (ht : ∀ x y, ∃ g, π g x = y)
    (f : G →* ∀ i, T i) (hf : Function.Surjective f)
    (hk : ∀ g, (∀ x, π g x = x) → ∀ i, f g i = 1) :
    ∏ i, ν (T i) ≤ Nat.card X ^ (2 * GI.CFSG.Scale.outerPower) := by
  apply transitive_image_classified main π ht f hf
  intro g hg
  exact MonoidHom.mem_ker.mpr (funext (hk g (fun x =>
    DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x)))

include main in
theorem classified_pair {a : ℕ} (hx : Nat.card X ≤ a) (hy : Nat.card Y ≤ a)
    (p : G →* Equiv.Perm X) (q : G →* Equiv.Perm Y)
    (hp : ∀ x y, ∃ g, p g x = y) (hq : ∀ x y, ∃ g, q g x = y)
    (f : G →* ∀ i, T i) (hf : Function.Surjective f)
    (hk : ∀ g, (∀ x, p g x = x) → (∀ y, q g y = y) → ∀ i, f g i = 1) :
    ∏ i, ν (T i) ≤ a ^ (2 * GI.CFSG.Scale.outerPower + 2 * GI.CFSG.Scale.outerPower) := by
  have h : p.ker ⊓ q.ker ≤ f.ker := by
    intro g hg
    exact MonoidHom.mem_ker.mpr (funext (hk g
      (fun x => DFunLike.congr_fun (MonoidHom.mem_ker.mp hg.1) x)
      (fun y => DFunLike.congr_fun (MonoidHom.mem_ker.mp hg.2) y)))
  apply (two_transitive_classified main p q hp hq f hf h).trans
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _)

#print axioms minimum
#print axioms one_orbit
#print axioms subdirect
#print axioms classified
#print axioms classified_image
#print axioms classified_pair
#print axioms GI.Vector.Source.normal_surjective
#print axioms GI.Vector.Source.imprimitive
#print axioms GI.Vector.Source.abelian
#print axioms GI.Vector.Source.visible
#print axioms GI.Vector.Source.positions_transitive
#print axioms GI.Vector.Source.through_outer
#print axioms GI.Vector.Source.power
#print axioms GI.Vector.Source.action
#print axioms GI.Vector.Source.transitive
#print axioms GI.Vector.Source.two_transitive
#print axioms GI.Vector.Source.transitive_of_order
#print axioms GI.Vector.Source.two_transitive_of_order
#print axioms GI.Vector.Source.transitive_classified
#print axioms GI.Vector.Source.transitive_image_classified
#print axioms GI.Vector.Source.two_transitive_classified

end GI.Verification.TransitiveSourceAudit
