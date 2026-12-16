import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Height

/-!
# Independent tests for fixed-group cells and perfect central images

The tests state the fixed group, character witnesses, and height
budget explicitly. The first two equality tests use no separation
between distinct characters, no upper bound on the number of roots,
and no assumption that the ambient group is finite.
-/

namespace GI.Verification.GeckDiagramQuotientAudit

open GI.Geck.Bruhat GI.Height Subgroup

variable {G : Type} {ι : Type*} [Group G] (D : Datum G ι) [IsMulCommutative D.H]
    (inv : ∀ i, D.neg (D.neg i) = i)
    (sign : ∀ i, D.pos (D.neg i) ↔ ¬ D.pos i)
    (le : D.H ≤ D.N)
    (ker : ∀ n : D.N, D.σ n = 1 ↔ n.val ∈ D.H)
    (neg : ∀ n : D.N, ∀ i, D.σ n (D.neg i) = D.neg (D.σ n i))
    (act : ∀ n : D.N, ∀ i, (D.X i).map (MulAut.conj n.val).toMonoidHom = D.X (D.σ n i))
    (stab : ∀ n : D.N, (∀ i, D.pos i → D.pos (D.σ n i)) → n.val ∈ D.H)
    (F : Subgroup G) (nF : D.N ≤ F) (xF : ∀ i, D.X i ≤ F)
    (cells : ∀ g ∈ F, ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u*n*v)
    (reps : ∀ n ∈ D.N, ∃ r ∈ (⨆ i, D.X i), ∃ d ∈ D.H, n = r*d)
    {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Finite (L i)] (w : RootWeights D.H D.X L)
    (sq : ∀ i (a : (L i)ˣ), ∃ h : D.H, h.val ∈ (⨆ j, D.X j) ∧ w.χ i h = a^2)
    (hq : ∀ i, 4 ≤ Nat.card (L i))

include inv sign le ker neg act stab nF xF cells reps

theorem fixed_product :
    (∀ g ∈ F, ∃ r ∈ (⨆ i, D.X i), ∃ d ∈ D.H, g = r*d) ∧
    ⁅F,F⁆ ≤ (⨆ i, D.X i) := by
  have h : D.ActionLaws := ⟨inv,sign,le,ker,neg,act,stab⟩
  have fixed : D.Fixed F := ⟨nF,xF,cells,reps⟩
  exact ⟨fun _ hx => D.fixed_product h fixed hx,D.derived_le_roots h fixed⟩

include sq hq

theorem derived :
    ⁅F,F⁆ = (⨆ i, D.X i) ∧
    (_root_.commutator F).map F.subtype = (⨆ i, D.X i) ∧
    ⁅(⨆ i, D.X i),(⨆ i, D.X i)⁆ = (⨆ i, D.X i) := by
  have h : D.ActionLaws := ⟨inv,sign,le,ker,neg,act,stab⟩
  have fixed : D.Fixed F := ⟨nF,xF,cells,reps⟩
  exact ⟨D.derived_eq h fixed w sq hq,D.derived_map h fixed w sq hq,D.roots_perfect w sq hq⟩

variable (hd : Disjoint D.opposite D.U)
    (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
    (faithful : ∀ d : D.H, (∀ i, w.χ i d = 1) → d = 1)
    {T : Type} [Group T] [Group.IsPerfect T]

include hd cu faithful

theorem centerless : center ((⨆ i, D.X i) : Subgroup G) = ⊥ :=
  D.center_roots ⟨inv,sign,le,ker,neg,act,stab⟩ ⟨nF,xF,cells,reps⟩ hd w sq hq cu faithful

theorem perfect_image (J : Subgroup G) (hJ : ⁅F,F⁆ ≤ J) (hj : J ≤ F)
    (q : J →* T) (onto : Function.Surjective q) (central : q.ker ≤ center J) :
    Nonempty (((⨆ i, D.X i) : Subgroup G) ≃* T) :=
  D.roots_equiv ⟨inv,sign,le,ker,neg,act,stab⟩ ⟨nF,xF,cells,reps⟩ hd w sq hq cu faithful
    J hJ hj q onto central

variable [Finite ι] [Finite F] [Finite T] {p : ℕ} [Fact p.Prime]
    (hu : IsPGroup p D.U) (ht : ¬ p ∣ Nat.card D.H)
    (conj : ∃ g ∈ F, D.U.map (MulAut.conj g).toMonoidHom = D.opposite)
    (sep : ∀ i j, (D.pos i ↔ D.pos j) → i ≠ j →
      ∃ h : D.H, h.val ∈ (⨆ k, D.X k) ∧ w.χ i h = 1 ∧ w.χ j h ≠ 1)
    (cv : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Coordinates D.opposite)
    (hc : Nat.card ι ≤ 240)

include hu ht conj sep cv hc

theorem ambient (J : Subgroup G) (hJ : ⁅F,F⁆ ≤ J) (hj : J ≤ F)
    (q : J →* T) (onto : Function.Surjective q) (central : q.ker ≤ center J) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧
      ∀ U : Subgroup (MulAut T ⧸ GI.Simple.inner T), At e U :=
  D.low_intermediate ⟨inv,sign,le,ker,neg,act,stab⟩ ⟨nF,xF,cells,reps⟩ hu ht hd conj
    w sq hq sep cu cv hc faithful J hJ hj q onto central

theorem nested (J : Subgroup F) (hJ : _root_.commutator F ≤ J)
    (q : J →* T) (onto : Function.Surjective q) (central : q.ker ≤ center J) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧
      ∀ U : Subgroup (MulAut T ⧸ GI.Simple.inner T), At e U :=
  D.low_nested ⟨inv,sign,le,ker,neg,act,stab⟩ ⟨nF,xF,cells,reps⟩ hu ht hd conj
    w sq hq sep cu cv hc faithful J hJ q onto central

theorem represented {A : Type*} [Group A] (f : A →* G) (hf : Function.Injective f)
    (he : f.range = F) (J : Subgroup A) (hJ : _root_.commutator A ≤ J)
    (q : J →* T) (onto : Function.Surjective q) (central : q.ker ≤ center J) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧
      ∀ U : Subgroup (MulAut T ⧸ GI.Simple.inner T), At e U :=
  D.low_image ⟨inv,sign,le,ker,neg,act,stab⟩ ⟨nF,xF,cells,reps⟩ hu ht hd conj
    w sq hq sep cu cv hc faithful f hf he J hJ q onto central

#print axioms Datum.fixed_eq_sup
#print axioms Datum.fixed_normalizes_roots
#print axioms Datum.derived_le_roots
#print axioms Datum.roots_perfect
#print axioms Datum.derived_eq
#print axioms Datum.derived_map
#print axioms Datum.inside_action
#print axioms Datum.inside_generation
#print axioms Datum.inside_cells
#print axioms Datum.roots_conjugate
#print axioms Datum.fixed_normalizer
#print axioms RootWeights.cut
#print axioms RootWeights.Coordinates.cut
#print axioms Datum.cut_squares
#print axioms Datum.cut_positive
#print axioms Datum.cut_negative
#print axioms Datum.cut_cu
#print axioms Datum.cut_cv
#print axioms Datum.centralizer_in_U
#print axioms Datum.center_roots
#print axioms Datum.low_roots
#print axioms central_restriction
#print axioms central_precomp
#print axioms intermediate_image
#print axioms Datum.roots_equiv
#print axioms Datum.low_intermediate
#print axioms Datum.low_nested
#print axioms Datum.low_image
#print axioms fixed_product
#print axioms derived
#print axioms centerless
#print axioms perfect_image
#print axioms ambient
#print axioms nested
#print axioms represented

end GI.Verification.GeckDiagramQuotientAudit
