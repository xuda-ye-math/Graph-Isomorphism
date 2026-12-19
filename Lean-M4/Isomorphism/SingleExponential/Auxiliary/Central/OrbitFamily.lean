import Isomorphism.SingleExponential.Auxiliary.Central.Visit

/-!
# Restricting the input to one orbit

Only the numbering of labels changes. In particular the field
coordinates, the given semilinear maps, and the matrices of the
chosen projective representatives are reused without conversion.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (k : q.Orbit)

abbrev base := q.partition.base k
abbrev charts : (q.partition.sub k).Chart q.v.act := (q.sub k).chart (q.base k) (q.partition.transitive k)
abbrev space := (q.sub k).enlarged (q.base k)
abbrev parts : Native.Parts q.K where
  I := q.Orbit
  order := q.orbits
  term := q.space

abbrev result := q.parts.combined
abbrev injection := q.partition.includeMap (π := q.v.act) q.charts
abbrev Arg := Prescription.Partition.Tests (Fin q.v.n) q.width
abbrev arguments : Axes q.Arg := (Axes.fin q.width).sum q.expanded

scoped instance argFinite : Fintype q.Arg := Fintype.ofEquiv _ q.arguments.number.symm

abbrev domain := q.arguments.vectors q.K
abbrev action := Prescription.Partition.arguments q.v.act q.width
abbrev operator := q.partition.op (π := q.v.act) q.charts q.tag
abbrev recipe := q.partition.recipe (π := q.v.act) q.charts q.tag

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem arguments : Axes.Visible Γ (fun a => (q a).K) (fun a => (q a).arguments) :=
  (show Axes.Visible Γ (fun a => (q a).K) (fun a => Axes.fin (q a).width) from
    ⟨h.base,h.width⟩).sum h.expanded

theorem domain : Native.Visible Γ (fun a => (q a).domain) := h.arguments.vectors

variable (k : ∀ a, (q a).Orbit)
    (hk : Num Γ (fun a => ((q a).orbits.number (k a)).val))
include hk
theorem sub : Visible Γ (fun a => (q a).sub (k a)) := by
  refine ⟨h.base,h.degree,h.budget,h.generators,((h.members k hk).axes h.labels).size,?_,?_,?_,?_⟩
  · intro β Δ e r i hi
    have m := (h.pull e r.port r.value).members _ (hk.pull e r.port r.value)
    have v := h.read r (fun z => (i z).val) (m.original i hi)
    exact ⟨v.left,v.right,v.size,v.arithmetic⟩
  · intro β Δ e r i hi g hg
    have m := (h.pull e r.port r.value).members _ (hk.pull e r.port r.value)
    exact m.rank (fun z => ((q (e z)).sub (k (e z))).P.ρ.act (i z) (g z))
      (h.move r (fun z => (i z).val) (m.original i hi) g hg)
  · intro β Δ e r i j hi hj g hg u x hx
    have m := (h.pull e r.port r.value).members _ (hk.pull e r.port r.value)
    exact h.change r (fun z => (i z).val) (fun z => (j z).val)
      (m.original i hi) (m.original j hj) g hg (fun z => congrArg Subtype.val (u z)) x hx
  intro β Δ e r i j hi hj g hg u x y hx hy
  have m := (h.pull e r.port r.value).members _ (hk.pull e r.port r.value)
  exact h.entry r (fun z => (i z).val) (fun z => (j z).val)
    (m.original i hi) (m.original j hj) g hg (fun z => congrArg Subtype.val (u z)) x y hx hy

theorem baseIndex :
    Num Γ (fun a => ((q a).sub (k a)).rank ((q a).base (k a))) :=
  (h.members k hk).rank (fun a => (q a).base (k a)) (h.roots.original k hk)

theorem space : Native.Visible Γ (fun a => (q a).space (k a)) :=
  (h.sub k hk).enlarged _ (h.baseIndex k hk)

omit hk in
theorem parts : Native.Parts.Visible Γ (fun a => (q a).parts) := by
  refine ⟨h.orbits,?_⟩
  intro β Δ e r j hj
  exact (h.pull e r.port r.value).space j hj

omit hk in
theorem result : Native.Visible Γ (fun a => (q a).result) := h.parts.combined

theorem group (v : ∀ a, (q a).P.W)
    (hv : Word Γ (fun a => (q a).original.vector (v a))) :
    Word Γ (fun a => ((q a).sub (k a)).original.vector ((q a).partition.group (v a) (k a))) := by
  apply (h.sub k hk).pieces.pack (fun a => (q a).partition.group (v a) (k a))
  intro β Δ e r x hx
  have t := h.pull e r.port r.value
  have b := (t.members _ (hk.pull e r.port r.value)).original x hx
  exact t.pieces.get (fun z => v (e z)) (hv.pull e r.port r.value) (fun z => (x z).val) b

omit hk in
theorem injection (v : ∀ a, (q a).P.W)
    (hv : Word Γ (fun a => (q a).original.vector (v a))) :
    Word Γ (fun a => (q a).result.vector ((q a).injection (v a))) := by
  apply h.parts.pack (fun a => (q a).injection (v a))
  intro β Δ e r x hx
  have t := h.pull e r.port r.value
  have b := t.group x hx (fun z => v (e z)) (hv.pull e r.port r.value)
  exact (t.sub x hx).chartInclude _ (t.baseIndex x hx)
    (fun z => (q (e z)).partition.transitive (x z)) _ b

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
