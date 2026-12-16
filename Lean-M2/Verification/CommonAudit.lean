import GIReduce.Auxiliary.Common.Initial
import GIReduce.Auxiliary.Common.Driver
import GIReduce.Auxiliary.Common.Origin

/-!
# Read the common equation in the original physical variables

Retain both coefficient witnesses, including for a nonfaithful
action. The order of the two common algebra units is checked by
evaluation on the physical vector, before any history refinement.
-/

noncomputable section

namespace GI.Verification.CommonAudit

open GI.Auxiliary GI.Auxiliary.Projection GI.Auxiliary.Common
open Module GI.Position.Batches

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V} {x y : V}
  [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
  (T : Projection.Common A B x y l r n)
variable [DecidableEq F] {m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F A.coeff)

include b a in
theorem correspondence (g : G) (h : H) :
    (∃ u : A.coeffˣ, ∃ v : B.coeffˣ, v.val.val.unop ((B.action h).val.unop
      (u.val.val.unop ((A.action g).val.unop x))) = y) ↔
    ∃ p q : T.data.Mˣ, (∃ u : A.coeffˣ,
        u.val.val.unop ((A.action g).val.unop x) = T.data.read p.val) ∧
      (∃ v : B.coeffˣ, v.val.val.unop ((B.action h).val.unop x) = T.data.read q.val) ∧
      q*p = T.targetUnit := by
  change (g,h) ∈ A.solutions B x y ↔ _
  rw [T.transport b a]
  rfl

theorem dimension : (T.basis b a).1 ≤ n := T.dimension b a

#print axioms correspondence
#print axioms dimension
#print axioms Regular.Supports.initial
#print axioms Regular.Supports.kernel_unit
#print axioms Regular.Supports.normalizes
#print axioms Regular.Supports.Lifts.generated
#print axioms Regular.Supports.Lifts.span_exact
#print axioms Regular.test_iff
#print axioms Regular.test_some
#print axioms Regular.Supports.update

#print axioms GI.Auxiliary.Projection.Common.ready

section Restart

open GI.Auxiliary.Common.Regular GI.FiniteAlgebra

variable {M : Type*} [Ring M] [Algebra F M] [Finite M]
  {R : Regular F V M} {t : ℕ} {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t}
  {S : Set (G × H)} {C : Subalgebra F M}

def Exact (r : Record.Ready f g S) :=
  let W := r.1
  let z := r.2.val
  f.support.span W = W ∧ g.support.span W.op = W.op ∧ z.target.val ∈ W ∧
  (∀ i, ∃ p, R.Label A i p ∧ p.val ∈ W) ∧
  (∀ j, ∃ q, R.flip.Label B j (turn q) ∧ q.val ∈ W) ∧
  (∀ i j, (i,j) ∈ S ↔
    ∃ p q, R.Label A i p ∧ R.flip.Label B j (turn q) ∧
    p.val ∈ W ∧ q.val ∈ W ∧ q*p = z.target)

omit [DecidableEq F] [Finite (RowEnd F V)] in
theorem exact_all (r : Record.Ready f g S) : Exact r := by
  obtain ⟨W,z,hz⟩ := r
  refine ⟨hz.1,hz.2,z.inside,z.first_full,z.second_full,?_⟩
  intro i j
  exact Iff.trans (Set.ext_iff.mp z.exact _) Iff.rfl

def Pass (e : Record.Restart f g S C) : Prop :=
  match e with
  | .empty _ => S = ∅
  | .proper (.inl p) => S ⊆ Prod.fst ⁻¹' p.restriction ∧ (@Prod.fst G H) ⁻¹' p.restriction ≠ Set.univ
  | .proper (.inr p) => S ⊆ Prod.snd ⁻¹' p.restriction ∧ (@Prod.snd G H) ⁻¹' p.restriction ≠ Set.univ
  | .smaller r _ => Exact r ∧ finrank F r.1 < finrank F C

omit [DecidableEq F] [Finite (RowEnd F V)] in
theorem valid (e : Record.Restart f g S C) : Pass e := by
  cases e with
  | empty h => exact h
  | proper w =>
    cases w with
    | inl p =>
      have h := p.pull (MonoidHom.fst G H) (fun i => ⟨(i,1),rfl⟩)
        (U := S) (Set.Subset.refl _)
      exact ⟨h.1,h.2.1⟩
    | inr p =>
      have h := p.pull (MonoidHom.snd G H) (fun j => ⟨(1,j),rfl⟩)
        (U := S) (Set.Subset.refl _)
      exact ⟨h.1,h.2.1⟩
  | smaller r h =>
    let := Module.Finite.of_basis f.common
    exact ⟨exact_all r,Record.dim_drop h⟩

variable {W : Type*} [Ring W] [Algebra F W] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (z : Record f g S C)
  (π : C →ₐ[F] W) (hs : Function.Surjective π) (c : Coordinates F W) (ls ns : List W)

theorem reduction (h : ∃ x ∈ rowSpan F ls, ∃ y : W, x*y ∉ rowSpan F ls)
    (hf : ∀ i j p q, R.Label A i p → R.flip.Label B j (turn q) → ∀ hp : p.val ∈ C,
      q.val ∈ C → q*p = z.target →
      Window.move (rowSpan F ls) (Window.residue π (restrictUnit C p hp)) = rowSpan F ns) :
    Pass (z.descend π d hs c ls ns h hf) :=
  valid _

#print axioms exact_all
#print axioms reduction
#print axioms Record.visits
#print axioms Record.steps

end Restart

end GI.Verification.CommonAudit
