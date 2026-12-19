import GIMachine.Auxiliary.SingleExponential.Central.Axes
import GIMachine.Auxiliary.SingleExponential.Central.Problem
import GITheory.Auxiliary.SingleExponential.Central.Prescription

/-!
# Visible semilinear families

A display gives bases of the coefficient fields over one base field.
Their prime bases use the same order of the base residues. Arbitrary
visible labels admit queries for the action, the field transport and
the chosen entries of the projective factor.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

structure Family where
  K : Ground
  v : Atom.View
  I : Type
  [enum : Fintype I]
  [test : DecidableEq I]
  labels : Axes I
  P : Prescription K.F v.G I
  m : I → ℕ
  b : ∀ i, Basis (Fin (m i)) K.F (P.K i)
  l : List v.G
  top : listGroup l = ⊤

namespace Family

attribute [instance] enum test

variable (q : Family) (i : q.I)

instance finite : Finite q.v.G := Finite.of_injective q.v.act q.v.faithful

abbrev rank (j : q.I) := (q.labels.number j).val

abbrev extension : Native q.K where
  V := q.P.K i
  m := q.m i
  basis := q.b i

scoped instance primeAlgebra : Algebra (ZMod q.K.p) (q.P.K i) :=
  Algebra.compHom (q.P.K i) (algebraMap (ZMod q.K.p) q.K.F)

scoped instance scalarTower : IsScalarTower (ZMod q.K.p) q.K.F (q.P.K i) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev field : Ground where
  p := q.K.p
  F := q.P.K i
  decF := Classical.typeDecidableEq _
  k := q.m i * q.K.k
  e := tower q.K.e (q.b i)

theorem scalar (x : q.P.K i) : (q.field i).scalar x = (q.extension i).vector x := rfl

abbrev axis := (Axes.fin (q.P.p i)).product (Axes.fin (q.P.d i))

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (Γ : Formula.Context α) (q : α → Family)

structure Local (j : ∀ a, (q a).I) : Prop where
  left : Num Γ (fun a => (q a).P.p (j a))
  right : Num Γ (fun a => (q a).P.d (j a))
  size : Num Γ (fun a => (q a).m (j a))
  arithmetic : Nonunit.Visible Γ (fun a => ((q a).field (j a)).e)

structure Visible : Prop where
  base : Nonunit.Visible Γ (fun a => (q a).K.e)
  degree : Num Γ (fun a => (q a).v.n)
  budget : Num Γ (fun a => 2 ^ (q a).v.n)
  generators : PermList Γ (fun a => (q a).l.map (q a).v.act)
  count : Num Γ (fun a => (q a).labels.size)
  read : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ a, (q (e a)).I, Num Δ (fun a => (q (e a)).rank (j a)) → Local Δ (q ∘ e) j
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ a, (q (e a)).I, Num Δ (fun a => (q (e a)).rank (j a)) →
    ∀ g : ∀ a, (q (e a)).v.G, Scan.Table Δ (fun a => (q (e a)).v.act (g a)) →
      Num Δ (fun a => (q (e a)).rank ((q (e a)).P.ρ.act (j a) (g a)))
  change : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ i j : ∀ a, (q (e a)).I, Num Δ (fun a => (q (e a)).rank (i a)) →
    Num Δ (fun a => (q (e a)).rank (j a)) →
    ∀ g : ∀ a, (q (e a)).v.G, Scan.Table Δ (fun a => (q (e a)).v.act (g a)) →
    ∀ u : ∀ a, (q (e a)).P.ρ.act (i a) (g a) = j a,
    ∀ x : ∀ a, (q (e a)).P.K (i a),
    Word Δ (fun a => ((q (e a)).field (i a)).scalar (x a)) →
      Word Δ (fun a => ((q (e a)).field (j a)).scalar ((q (e a)).P.σ (u a) (x a)))
  entry : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ i j : ∀ a, (q (e a)).I, Num Δ (fun a => (q (e a)).rank (i a)) →
    Num Δ (fun a => (q (e a)).rank (j a)) →
    ∀ g : ∀ a, (q (e a)).v.G, Scan.Table Δ (fun a => (q (e a)).v.act (g a)) →
    ∀ u : ∀ a, (q (e a)).P.ρ.act (i a) (g a) = j a,
    ∀ r : ∀ a, Fin ((q (e a)).P.d (i a)), ∀ s : ∀ a, Fin ((q (e a)).P.d (j a)),
    Num Δ (fun a => (r a).val) → Num Δ (fun a => (s a).val) →
      Word Δ (fun a => ((q (e a)).field (j a)).scalar ((q (e a)).P.δ (u a) (r a) (s a)))

end Family
end GI.RAM.Auxiliary.SingleExponential.Lifts
