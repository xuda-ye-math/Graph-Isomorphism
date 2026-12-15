import GITheory.Group.Height.Outer.Orthogonal.Cover.Family

/-!
# Independent checks of orthogonal coordinates and small dimensions

The coordinate comparison is tested on arbitrary vectors. The split
case uses the concrete matrix determinant, in all characteristics.
The family conclusion expands the regular chart hypotheses and states
the central kernel as an elementwise equivalence.
-/

namespace GI.Verification.OrthogonalCoverAudit

open GI.Height.OuterBudget.Quad GI.Orthogonal Matrix

universe v

variable {F V : Type v} [Field F] [AddCommGroup V] [Module F V]
    {T : Type*} [Group T]

theorem columns [Finite F] [Finite V] (Q : QuadraticForm F V)
    (hn : 3 ≤ Module.finrank F V) (hd : Q.polarBilin.Nondegenerate)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    ∃ (Z : Type v) (_ : AddCommGroup Z) (_ : Module F Z) (_ : Finite Z)
      (R : QuadraticForm F Z) (E : ((F × F) × Z) ≃ₗ[F] V) (a : Omega R ≃* omegaGroup Q)
      (q : Omega R →* T), R.polarBilin.Nondegenerate ∧
        Module.finrank F V = 2 + Module.finrank F Z ∧
        (∀ x, Q (E x) = x.1.1 * x.1.2 + R x.2) ∧
        (∀ g x, (a g).val (E x) = E (g.val x)) ∧
        (∀ t, ∃ g, q g = t) ∧ ∀ g, q g = 1 ↔ ∀ k, k*g = g*k := by
  have hr : Q.radical = ⊥ := by
    apply bot_unique
    intro x hx
    exact hd.1 x (fun y => LinearMap.congr_fun hx.2 y)
  obtain ⟨P⟩ := plane hr hn
  obtain ⟨q,hq,hk⟩ := cover_of_plane P e
  let a : Omega P.tail ≃* omegaGroup Q := derivedEquiv P.coords (B := form P.tail)
    (Q := Q) P.value
  refine ⟨P.rest,inferInstance,inferInstance,inferInstance,P.tail,P.coords,a,q,
    P.nondegenerate hd,P.dimension,P.value,?_,hq,?_⟩
  · exact derivedEquiv_apply P.coords (B := form P.tail) (Q := Q) P.value
  intro g
  change g ∈ q.ker ↔ _
  rw [hk,Subgroup.mem_center_iff]

theorem multiplication (g : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (hg : ∀ x, (g x).det = x.det) (h₁ : g 1 = 1) :
    (∀ x y, g (x*y) = g x * g y) ∨ (∀ x y, g (x*y) = g y * g x) :=
  Split.orientation g hg h₁

theorem ordered_product (g : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (hg : g ∈ ⁅group (fun x : Matrix (Fin 2) (Fin 2) F => x.det),
      group (fun x : Matrix (Fin 2) (Fin 2) F => x.det)⁆) :
    ∀ x y z, g (x * y.adjugate * z) = g x * (g y).adjugate * g z :=
  Split.derived_le hg

theorem split_excluded [Finite F] [IsSimpleGroup T] [Group.IsPerfect T]
    (hf : 3 ≤ Nat.card F) (q : Split.derived F →* T) (hq : ∀ t, ∃ g, q g = t)
    (hk : ∀ g, q g = 1 → ∀ k, k*g = g*k) : False :=
  Split.obstruction hf q hq (fun g hg => Subgroup.mem_center_iff.mpr (hk g hg))

theorem anisotropic [Finite F] [Finite V] [IsSimpleGroup T] [Group.IsPerfect T]
    (R : QuadraticForm F V) (hd : R.polarBilin.Nondegenerate) (hf : 3 ≤ Nat.card F)
    (q : Omega R →* T) (hq : ∀ t, ∃ g, q g = t)
    (hk : ∀ g, q g = 1 → ∀ k, k*g = g*k) (hn : Module.finrank F V = 2) :
    ∀ v, R v = 0 → v = 0 :=
  no_split R hd hf q hq (fun g hg => Subgroup.mem_center_iff.mpr (hk g hg)) hn

set_option exponentiation.threshold 1024 in
theorem family [Finite F] [Finite V] [IsSimpleGroup T] [Group.IsPerfect T]
    (Q : QuadraticForm F V) (hQ : Q.radical = ⊥) (hn : 3 ≤ Module.finrank F V)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    Nat.card T ≤ 2^1024 ∨
      (∃ (n : ℕ) (K : Type v) (_ : Field K) (_ : Finite K),
        Nonempty ((symplecticGroup (Fin (n+1)) K ⧸
          Subgroup.center (symplecticGroup (Fin (n+1)) K)) ≃* T)) ∨
      ∃ (K Z : Type v) (_ : Field K) (_ : AddCommGroup Z) (_ : Module K Z)
        (_ : Finite K) (_ : Finite Z) (R : QuadraticForm K Z) (q : Omega R →* T),
        R.polarBilin.Nondegenerate ∧ 1 ≤ Module.finrank K Z ∧
        (16 < Nat.card K ∨ 5 ≤ Module.finrank K Z) ∧
        (Module.finrank K Z = 2 → ∀ v, R v = 0 → v = 0) ∧
        (∀ t, ∃ g, q g = t) ∧ ∀ g, q g = 1 ↔ ∀ k, k*g = g*k := by
  have h : Simple.ProjectiveOrthogonal.{_,v} T := ⟨F,V,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,Q,hQ,hn,⟨e⟩⟩
  rcases h.regular_cases with hs|hp|⟨K,Z,_,_,_,_,_,R,q,hr,hf,hq,hk⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl hp)
  refine Or.inr (Or.inr ⟨K,Z,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,R,q,hr.nondeg,hr.nontrivial,hf,hr.two,hq,fun g => ?_⟩)
  change g ∈ q.ker ↔ _
  rw [hk,Subgroup.mem_center_iff]

#print axioms GI.Orthogonal.transport_group
#print axioms GI.Orthogonal.transport_derived
#print axioms GI.Orthogonal.derivedEquiv_apply
#print axioms GI.Orthogonal.derivedEquiv_symm_apply
#print axioms GI.Orthogonal.Plane.nondegenerate
#print axioms cover_of_plane
#print axioms GI.Height.OuterBudget.Quad.cover
#print axioms small_field
#print axioms Split.product_choice
#print axioms Split.orientation
#print axioms Split.alternatives
#print axioms Split.derived_le
#print axioms Split.derived_product
#print axioms Split.left_pair
#print axioms Split.right_action
#print axioms Split.commuting_pair
#print axioms Split.obstruction
#print axioms Split.matrix_model
#print axioms no_split
#print axioms GI.Simple.ProjectiveOrthogonal.regular_cases
#print axioms columns
#print axioms multiplication
#print axioms ordered_product
#print axioms split_excluded
#print axioms anisotropic
#print axioms family

end GI.Verification.OrthogonalCoverAudit
