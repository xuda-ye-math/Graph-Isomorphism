import GIMachine.Auxiliary.SingleExponential.Central.Source
import Isomorphism.SingleExponential.Auxiliary.Central.Solve
import Isomorphism.SingleExponential.Auxiliary.Central.Reduction
import Isomorphism.SingleExponential.Affine.Scalar

/-!
# The normalized subgroup and its cosets on the permutation tape

The forest inspector retains the order of the actual numbered action.
The compressed subgroup list supports both the complement solver
and the bounded coset search for induction.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Quartic.Inflation First.Affine.Chart

namespace Source

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {s : α → Source}

structure Visible (Γ : Formula.Context α) (s : α → Source) : Prop where
  input : Input.Ready Γ (fun i => (s i).q)
  cap : Num Γ (fun i => 2 ^ (s i).q.v.n)
  generators : PermList Γ (fun i => (s i).l.map (s i).q.v.act)

namespace Visible

variable (h : Visible Γ s)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Visible Δ (fun i => s (e i)) :=
  ⟨h.input.pull e r he,h.cap.pull e r he,Word.pull h.generators e r he⟩

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => s z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem group : PermList Γ (fun i => (s i).frame.l.map (s i).q.v.act) := by
  let q := fun i => (s i).instanceOf
  have hn : Num Γ (fun i => (q i).degree) := h.input.degree.congr fun i => (s i).degree.symm
  have hb : Num Γ (fun i => 2 ^ (q i).degree) :=
    h.cap.congr fun i => congrArg (2 ^ ·) (s i).degree.symm
  have l : PermList Γ (fun i => (s i).l.map (Adaptive.action (q i))) :=
    Word.congr h.generators fun i => (Scalar.ordered (s i).l (s i).q.v.act).symm
  have v := Adaptive.ForestRAM.reduce (q := q) (fun i => (s i).l) (fun i => (s i).top) hn hb l
  exact Word.congr v.generators fun i => Scalar.ordered (s i).frame.l (s i).q.v.act

theorem basis :
    PermList Γ (fun i => (s i).basis.map ((s i).q.v.restrict (s i).H).act) := by
  apply Word.congr h.group
  intro i
  dsimp only
  rw [← (s i).frame.local_map,List.map_map]
  rfl

theorem computed : Node.Computed Γ (p := fun i => (s i).node) (fun i => (s i).result) :=
  h.input.series h.cap (fun i => (s i).H) (fun i => (s i).series)
    (fun i => (s i).basis) (fun i => (s i).generates) h.basis

theorem member (g : ∀ i, (s i).q.v.G) (hg : Scan.Table Γ (fun i => (s i).q.v.act (g i))) :
    Num Γ (fun i => bit (g i ∈ (s i).H)) := by
  apply (h.group.member hg h.input.degree).congr
  intro i
  rw [listGroup_map,Subgroup.mem_map_iff_mem (s i).q.v.faithful,(s i).frame.top]

theorem representatives :
    PermList Γ (fun i => (s i).packet.tails.map (s i).q.v.act) := by
  have hn := h.input.degree
  have hb : Num Γ (fun i => (s i).cap) :=
    (Cap.fixed_power h.cap 242).congr fun i => by rw [Source.cap,← pow_mul,Nat.mul_comm]
  apply Solvable.Selection.tails_word (fun i => (s i).H) (fun i => (s i).q.v.act)
    (fun i => (s i).l) (fun i => (s i).test) (fun i => (s i).valid)
    hn hb h.generators (fun i => (s i).index)
  intro β Δ e r he g k hg hk
  have a := h.pull (Δ := Δ) e r he
  have d := a.input.degree
  have t : Scan.Table Δ (fun i => (s (e i)).q.v.act (g i * (k i)⁻¹)) := by
    apply Word.congr (hg.mul (hk.inv d) d)
    intro i
    simp only [map_mul,map_inv]
  exact (a.member _ t).congr fun i => congrArg bit (propext (cosets_iff _ _ _).symm)


end Visible
end Source

end GI.RAM.Auxiliary.SingleExponential.Lifts
