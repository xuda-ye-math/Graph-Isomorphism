import Isomorphism.SingleExponential.Auxiliary.Central.Offsets
import Isomorphism.SingleExponential.Auxiliary.Central.Tests

/-!
# Native coordinates of the enlarged spaces

Each original coordinate is written in its own field basis over the
base field. The added coordinates use the single field at the chosen
source of the orbit.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (i : q.I)

abbrev coordinates {J : Type} [Fintype J] (a : Axes J) : Native.Parts q.K where
  I := J
  order := a
  term _ := q.extension i

abbrev block := (q.coordinates i (q.axis i)).combined

abbrev pieces : Native.Parts q.K where
  I := q.I
  order := q.labels
  term := q.block

abbrev original := q.pieces.combined
abbrev attached := (q.coordinates i (q.total i)).combined
abbrev enlarged := q.original.sum (q.attached i)

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem labels : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).labels) :=
  ⟨h.base,h.count⟩

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem coordinates {J : α → Type} [∀ a, Fintype (J a)]
    {t : ∀ a, Axes (J a)}
    (ht : Axes.Visible Γ (fun a => (q a).field (i a)) t) :
    Native.Parts.Visible Γ (fun a => (q a).coordinates (i a) (t a)) := by
  refine ⟨⟨h.base,ht.size⟩,?_⟩
  intro β Δ e r x hx
  exact (h.extension i hi).pull e r.port r.value

theorem block : Native.Visible Γ (fun a => (q a).block (i a)) :=
  (h.coordinates i hi (h.axis i hi)).combined

omit hi in
theorem pieces : Native.Parts.Visible Γ (fun a => (q a).pieces) := by
  refine ⟨h.labels,?_⟩
  intro β Δ e r x hx
  exact (h.pull e r.port r.value).block x hx

omit hi in
theorem original : Native.Visible Γ (fun a => (q a).original) := h.pieces.combined

theorem attached : Native.Visible Γ (fun a => (q a).attached (i a)) :=
  (h.coordinates i hi (h.total i hi)).combined

theorem enlarged : Native.Visible Γ (fun a => (q a).enlarged (i a)) :=
  h.original.sum (h.attached i hi)

end Family.Visible

namespace Axes.Visible

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I : α → Type} [∀ i, Fintype (I i)] {a : ∀ i, Axes (I i)}

theorem sumScalars (h : Visible Γ K a) (x : ∀ i, I i → (K i).F)
    (hx : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ z, I (e z), Num Δ (fun z => ((a (e z)).number (j z)).val) →
      Word Δ (fun z => (K (e z)).scalar (x (e z) (j z)))) :
    Word Γ (fun i => (K i).scalar (∑ j, x i j)) := by
  let n := fun i => (a i).size
  let j := fun z : Σ i, Fin (n i) => (a z.1).atIndex z.2
  have hj : Num (Γ.bindFin n) (fun z => ((a z.1).number (j z)).val) :=
    (Num.finIndex Γ n).congr fun z => congrArg Fin.val ((a z.1).number.apply_symm_apply z.2).symm
  apply (Factor.field_sum h.field h.size (fun i k => x i ((a i).atIndex k))
    (hx (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ j hj)).congr
  exact fun i => congrArg (K i).scalar (Equiv.sum_comp (a i).number.symm (x i))

end Axes.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
