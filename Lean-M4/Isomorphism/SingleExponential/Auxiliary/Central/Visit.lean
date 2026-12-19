import GIMachine.Auxiliary.SingleExponential.Central.Orbits
import Isomorphism.SingleExponential.Auxiliary.Central.Transitive
import Isomorphism.SingleExponential.Auxiliary.Central.Selected
import GIMachine.Quartic.Binary.Increment

/-!
# Locating the orbit of a displayed label

Test reachability by the supplied coset representatives. A first
successful test over the original ordering locates the root.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open First.Quartic.LabelScheme

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem width : Num Γ (fun a => (q a).width) := Binary.width (Binary.ofNum h.count)

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem joined (j : ∀ a, (q a).I) (hj : Num Γ (fun a => (q a).rank (j a))) :
    Num Γ (fun a => bit ((q a).joined (i a) (j a))) := by
  let l := fun a => (q a).orbit (i a)
  let n := fun a => (l a).length
  let f := fun a => ⇑(q a).v.act
  have u := h.orbit i hi
  have m := Atom.Probe.count (l := l) (f := f) u
  have g := Atom.Probe.entries (l := l) (f := f) u h.degree
  have b := (h.liftFin n).act _ (hi.liftFin n) (fun z => (l z.1).get z.2) g
  have t := Axes.same (a := fun z : Σ a, Fin (n a) => (q z.1).labels) b (hj.liftFin n)
  apply (bit_exists (q := fun a k => (q a).P.ρ.act (i a) ((l a).get k) = j a) m t).congr
  exact fun a => congrArg bit (propext ((q a).joined_iff _ _).symm)

theorem root : Num Γ (fun a => (q a).rank ((q a).root (i a))) := by
  let n := fun a => (q a).labels.size
  let j := fun z : Σ a, Fin (n a) => (q z.1).labels.atIndex z.2
  have hj : Num (Γ.bindFin n) (fun z => (q z.1).rank (j z)) :=
    (Num.finIndex Γ n).congr fun z =>
      congrArg Fin.val ((q z.1).labels.number.apply_symm_apply z.2).symm
  apply firstFin (p := fun a k => (q a).joined (i a) ((q a).labels.atIndex k)) h.count
    ((h.liftFin n).joined _ (hi.liftFin n) j hj) (fun a => (q a).labels.number ((q a).root (i a)))
  · intro a
    rw [Axes.atIndex,Equiv.symm_apply_apply]
    exact (q a).reaches (i a)
  intro a k lt e
  have v := (q a).minimal _ _ e
  rw [rank,rank,Axes.atIndex,Equiv.apply_symm_apply] at v
  exact (Nat.not_lt_of_ge v) lt

omit hi in
theorem roots : Axes.Selection Γ (fun a => (q a).labels) (fun a x => (q a).root x = x) := by
  apply Axes.Selection.make h.labels
  intro β Δ e r x hx
  exact Axes.same (a := fun z => (q (e z)).labels) ((h.pull e r.port r.value).root x hx) hx

omit hi in
theorem orbits : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).orbits) :=
  h.roots.axes h.labels

theorem owner : Num Γ (fun a => ((q a).orbits.number ((q a).owner (i a))).val) :=
  h.roots.rank _ (h.root i hi)

omit hi

variable (k : ∀ a, (q a).Orbit)
    (hk : Num Γ (fun a => ((q a).orbits.number (k a)).val))
include hk
theorem members : Axes.Selection Γ (fun a => (q a).labels)
    (fun a x => (q a).owner x = k a) := by
  apply Axes.Selection.make h.labels
  intro β Δ e r x hx
  exact Axes.same (a := fun z => (q (e z)).orbits)
    ((h.pull e r.port r.value).owner x hx) (hk.pull e r.port r.value)

theorem tag (j : ∀ a, Fin (q a).width) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit ((q a).tag (k a) (j a) = true)) := by
  have v := Binary.digit (Binary.ofNum (h.roots.original k hk)) hj
  apply v.congr
  intro a
  rw [← Nat.toNat_testBit]
  change ((q a).tag (k a) (j a)).toNat = _
  cases (q a).tag (k a) (j a) <;> simp [bit]

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
