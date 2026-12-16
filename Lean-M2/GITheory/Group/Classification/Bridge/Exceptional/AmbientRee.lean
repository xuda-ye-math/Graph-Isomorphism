import GITheory.Group.Classification.Bridge.Exceptional.Ree
import GITheory.Group.Classification.Bridge.Geck.Group

/-!
# Ree groups without order formulas

There are at most twelve roots and two Cartan coordinates in type `G₂`.
The corresponding counts are forty-eight and four in type `F₄`. In either
case the whole ambient matrix group has at most `|K|^(52^2)` elements.
-/

namespace GI.Simple.ExceptionalBridge

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley
open _root_.CFSG.Assembly.LowTwoRank
open GeckBridge

theorem g2_size : (base .G2).support.card + Nat.card (Roots .G2) ≤ 52 := by
  have h : Geck.HasCartan (base .G2) CartanMatrix.G₂ :=
    ⟨node .G2, fun i j => (cartan_node .G2 i j).trans (by
      change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> decide +kernel)⟩
  rw [h.rank]
  exact (Nat.add_le_add_left (h.card Geck.Code.g2) _).trans (by decide)

theorem f4_size : (base .F4).support.card + Nat.card (Roots .F4) ≤ 52 := by
  have h : Geck.HasCartan (base .F4) CartanMatrix.F₄ :=
    ⟨node .F4, fun i j => (cartan_node .F4 i j).trans (by
      change Fin 4 at i j
      fin_cases i <;> fin_cases j <;> decide +kernel)⟩
  rw [h.rank]
  exact Nat.add_le_add_left (h.card Geck.Code.f4) _

/-- Count all endomorphisms in the same coordinate space. -/
theorem adjoint_dimension_order {τ : Tag} {n : ℕ}
    (hs : (base τ).support.card + Nat.card (Roots τ) ≤ n)
    (K : Type) [Field K] [Finite K] :
    0 < Nat.card (adjointGroup τ K) ∧ Nat.card (adjointGroup τ K) ≤ Nat.card K ^ (n ^ 2) := by
  rw [Nat.card_congr (equiv τ K).toEquiv]
  let : Finite (Geck.group (base τ) K) := Finite.of_injective
    (fun g : Geck.group (base τ) K => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  refine ⟨Nat.card_pos, ?_⟩
  have h := GI.Chevalley.order (H := Geck.group (base τ) K) (MonoidHom.id _)
    Function.surjective_id ((Geck.dimension (base τ) K).le.trans hs) (pow_one (Nat.card K)).symm.le
  rwa [one_mul] at h

/-- This version only uses the two explicit matrix maps and root counts. -/
theorem reeTits_of_roots (psi : SmallReeRoot) (rho : LargeReeRoot)
    {T : Type} [Group T] {t : StatedLieTag} {p f : ℕ} (h : ReeTitsModel T t p f) :
    BoundedRoot.{0,0} T (52^2) :=
  reeTits_of_ambient (adjoint_dimension_order g2_size) (adjoint_dimension_order f4_size)
    psi rho h

end GI.Simple.ExceptionalBridge
