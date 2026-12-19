import GIMachine.Auxiliary.SingleExponential.Central.Tags
import Isomorphism.SingleExponential.Auxiliary.Central.Input
import Isomorphism.SingleExponential.Auxiliary.Central.Axes

/-!
# Paired matrix computations during a permutation sift

Multiplication and inversion use exactly one normalization after the
matrix operation. The representation on arbitrary group elements is
queried by a sift on a supplied generating list.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Matrix.GeneralLinearGroup First.Labels Central

theorem Input.factor_word {α : Type} {Γ : Formula.Context α} {q : α → Input}
    (h : Native.Visible Γ (fun i => (q i).x)) (x : ∀ i, (q i).E)
    (hx : Word Γ (fun i => (q i).x.op ((q i).matrix (x i)))) :
    Word Γ (fun i => (q i).K.scalar ((q i).factor (x i)).val) :=
  let r := fun i => (q i).first
  let hv := h.axis r (Num.const _ 0)
  let hu := (h.liftSpace fun i => (q i).positive).opEval (fun i => (q i).matrix (x i))
    hx (fun i => (q i).x.basis (r i)) hv
  h.nativeLead _ hu (fun _ => moving _ _ _)

namespace Table

structure Visible {α : Type} (Γ : Formula.Context α) (t : α → Table) : Prop where
  native : Native.Visible Γ (fun i => (t i).q.x)
  degree : Num Γ (fun i => (t i).v.n)
  size : Num Γ (fun i => (t i).a.size)

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {t : α → Table}
    (h : Visible Γ t)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Visible Δ (fun i => t (e i)) :=
  ⟨h.native.pull e r hr,h.degree.pull e r hr,h.size.pull e r hr⟩

theorem liftFin (m : α → ℕ) : Visible (Γ.bindFin m) (fun z => t z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem axes : Axes.Visible Γ (fun i => (t i).q.K) (fun i => (t i).a) :=
  ⟨h.native.field,h.size⟩

theorem space : Lifts.Visible Γ (fun i => (t i).q.x.liftSpace (t i).q.positive) :=
  h.native.liftSpace (fun i => (t i).q.positive)

theorem normalize (g : ∀ i, (t i).v.G) (x : ∀ i, (t i).q.E)
    (M : ∀ i, GL (t i).r.I (t i).q.K.F)
    (he : ∀ i, (t i).q.D.pair (x i) (M i) = (t i).r.lift (g i))
    (hx : Word Γ (fun i => (t i).q.x.op ((t i).q.matrix (x i))))
    (hM : Word Γ (fun i => (t i).a.encode (t i).q.K (M i))) :
    Word Γ (fun i => (t i).tag (g i)) := by
  let c := fun i => (t i).q.factor (x i)
  have hc := Input.factor_word (q := fun i => (t i).q) h.native x hx
  have hs := h.axes.scalar c hc
  apply writePair
  · exact (h.native.canonical (fun i => (t i).q.positive)
      (fun i => (t i).q.matrix (x i)) hx).congr fun i =>
      congrArg (t i).q.x.op ((t i).point_eq _ _ _ (he i))
  exact (h.axes.mul (fun i => scalar _ (c i)) M hs hM).congr fun i =>
    congrArg ((t i).a.encode (t i).q.K) ((t i).normalize _ _ _ (he i))

theorem one : Word Γ (fun i => (t i).tag 1) :=
  h.normalize (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun i => (t i).q.D.pair_one.trans (map_one _).symm)
    (h.space.opOne.congr fun _ => by simp only [map_one]) h.axes.one

theorem mul (g k : ∀ i, (t i).v.G)
    (hg : Word Γ (fun i => (t i).tag (g i))) (hk : Word Γ (fun i => (t i).tag (k i))) :
    Word Γ (fun i => (t i).tag (g i * k i)) := by
  have a := readPair hg
  have b := readPair hk
  apply h.normalize (fun i => g i * k i) (fun i => (t i).point (g i) * (t i).point (k i))
    (fun i => (t i).small (g i) * (t i).small (k i))
  · intro i
    rw [← Extension.pair_mul,pair_small,pair_small,map_mul]
  · exact (h.space.opMul (fun i => (t i).q.matrix ((t i).point (g i)))
      (fun i => (t i).q.matrix ((t i).point (k i))) a.1 b.1).congr
        fun i => by simp only [map_mul]
  exact h.axes.mul (fun i => (t i).small (g i)) (fun i => (t i).small (k i)) a.2 b.2

theorem inv (g : ∀ i, (t i).v.G) (hg : Word Γ (fun i => (t i).tag (g i))) :
    Word Γ (fun i => (t i).tag (g i)⁻¹) := by
  have a := readPair hg
  apply h.normalize (fun i => (g i)⁻¹) (fun i => ((t i).point (g i))⁻¹)
    (fun i => ((t i).small (g i))⁻¹)
  · intro i
    rw [← Extension.pair_inv,pair_small,map_inv]
  · exact (h.space.opInv (fun i => (t i).q.matrix ((t i).point (g i))) a.1).congr
      fun i => by simp only [map_inv]
  exact h.axes.inv (fun i => (t i).small (g i)) a.2

theorem operations : Evaluate.Operations Γ (fun i => (t i).model) where
  degree := h.degree
  capacity := (((Num.const _ 2).mul h.space.opCap).add (Num.const _ 1)).add h.axes.space.opCap
  one := h.one
  multiply Δ e r hr := (h.pull (Δ := Δ) e r hr).mul
  invert Δ e r hr := (h.pull (Δ := Δ) e r hr).inv

theorem value (s : ∀ i, List (t i).v.G) (hs : ∀ i, listGroup (s i) = ⊤)
    (ht : Evaluate.Tagged Γ (fun i => (t i).model) s)
    (g : ∀ i, (t i).v.G) (hg : Scan.Table Γ (fun i => (t i).v.act (g i)))
    (x : ∀ i, (t i).q.E) (he : ∀ i, (t i).q.D.p (x i) = (t i).f (g i))
    (hx : Word Γ (fun i => (t i).q.x.op ((t i).q.matrix (x i)))) :
    Word Γ (fun i => (t i).a.encode (t i).q.K ((t i).r.value (g i) (x i) (he i))) := by
  have v := Evaluate.evaluate h.operations ht hs g hg
  let c := fun i => (t i).q.factor (x i)
  let A := fun i => scalar (t i).r.I (c i)
  have hc := Input.factor_word (q := fun i => (t i).q) h.native x hx
  have hi := h.axes.inv A (h.axes.scalar c hc)
  apply (h.axes.mul (fun i => (A i)⁻¹) (fun i => (t i).small (g i)) hi (readPair v).2).congr
  intro i
  exact congrArg ((t i).a.encode (t i).q.K)
    (inv_mul_eq_iff_eq_mul.mpr ((t i).normalize (g i) (x i) _
      ((t i).r.pair_value (g i) _ (he i))).symm)

end Visible

end Table

end GI.RAM.Auxiliary.SingleExponential.Lifts
