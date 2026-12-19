import GIMachine.Auxiliary.SingleExponential.Central.Coupled
import Isomorphism.SingleExponential.Auxiliary.Central.Returns
import Isomorphism.SingleExponential.Auxiliary.Central.Genuine
import Isomorphism.SingleExponential.Auxiliary.Central.Generator

/-!
# The chart at a transitive orbit and its matrix oracle

Build the projective input from the given return matrices, with the
original generator order. The same coupled action works for every
label in the refined orbit and for every cut.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (i : q.I)

abbrev chart (o : q.Transitive i) : q.P.Chart q.v.act where
  J := q.Place i
  E := q.expansion i o
  T := q.T i
  C := q.coupling i
  matchD := rfl
  a := (q.field i).generator
  generator := (q.field i).generates q.K.F
  copies := q.P.slots i q.v.act q.v.faithful (q.packet i)
  size := q.size i

theorem source_action (g : q.localGroup i) : (q.source i).q.v.act g = g.val :=
  DFunLike.congr_fun (q.context_action i) g

theorem return_entry (g : q.localGroup i) (x y : Fin (q.P.d i)) :
    q.P.δ ((q.returns i).fixed g) x y = (q.returns i).matrix g x y := rfl

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem firstAxis : Axes.Visible Γ (fun a => (q a).field (i a))
    (fun a => (q a).firstAxis (i a)) :=
  ⟨(h.atLabel i hi).arithmetic,(h.atLabel i hi).left⟩

theorem secondAxis : Axes.Visible Γ (fun a => (q a).field (i a))
    (fun a => (q a).secondAxis (i a)) :=
  ⟨(h.atLabel i hi).arithmetic,(h.atLabel i hi).right⟩

theorem returnMatrix (g : ∀ a, (q a).localGroup (i a))
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Word Γ (fun a => ((q a).secondAxis (i a)).encode ((q a).field (i a))
      (((q a).returns (i a)).matrix (g a))) := by
  let : ∀ a, Nonempty (Fin ((q a).P.d (i a))) := fun a => ⟨⟨0,(q a).P.hd _⟩⟩
  have w : Scan.Table Γ (fun a => (q a).v.act (((q a).returns (i a)).lift (g a))) :=
    Word.congr hg fun a => congrArg (Codec.permutation _).put
      ((q a).return_label (i a) (g a)).symm
  refine (h.secondAxis i hi).make (fun a => ((q a).returns (i a)).matrix (g a)) ?_
  intro β Δ e r he x y hx hy
  have result := h.entry (e := e) (Δ := Δ) ⟨r,he⟩ (fun z => i (e z)) (fun z => i (e z)) (hi.pull e r he) (hi.pull e r he)
    (fun z => ((q (e z)).returns (i (e z))).lift (g (e z))) (Word.pull w e r he)
    (fun z => ((q (e z)).returns (i (e z))).fixed (g (e z))) x y hx hy
  exact result.congr fun z => congrArg ((q (e z)).field (i (e z))).scalar
    ((q (e z)).return_entry (i (e z)) (g (e z)) (x z) (y z))

theorem source : Source.Visible Γ (fun a => (q a).source (i a)) := by
  let l := fun a => ((q a).cuts (i a)).l
  let m := fun a => (l a).length
  let u := fun a => (q a).source (i a)
  have cut := h.cuts i hi
  have hg := cut.generators
  have g : PermList Γ (fun a => (l a).map (u a).q.v.act) := by
    apply Word.congr hg
    intro a
    exact congrArg (fun f : (q a).localGroup (i a) →* Perm (q a).v.n =>
      (Codec.permutation _).list.put ((l a).map f)) ((q a).context_action (i a)).symm
  refine ⟨?_,h.budget,g⟩
  let M := fun a j => Rows.action (((q a).returns (i a)).matrix ((l a).get j))
  have act := Atom.Probe.entries (l := l) (f := fun a => ((q a).localGroup (i a)).subtype)
    hg h.degree
  refine Input.ready (q := fun a => (q a).input (i a)) (h.secondAxis i hi).vectors h.degree l
    (fun a => ((q a).cuts (i a)).top) g M ?_ ?_
  · intro a j
    exact ⟨1,fun v => by rw [Units.val_one,one_smul]; rfl⟩
  exact (h.liftFin m).returnMatrix (fun z => i z.1) (hi.liftFin m) (fun z => (l z.1).get z.2) act

theorem partner : Axes.Visible Γ (fun a => (q a).field (i a))
    (fun a => (q a).partner (i a)) := (h.source i hi).axes

theorem tensor : Axes.Visible Γ (fun a => (q a).field (i a))
    (fun a => (q a).tensor (i a)) := (h.secondAxis i hi).product (h.partner i hi)

theorem genuine (g : ∀ a, (q a).localGroup (i a))
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Word Γ (fun a => ((q a).tensor (i a)).encode ((q a).field (i a))
      (((q a).coupling (i a)).m (g a))) :=
  (h.source i hi).genuine g (Word.congr hg fun a => congrArg (Codec.permutation _).put
    ((q a).source_action (i a) (g a)).symm)

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
