import GIReduce.Auxiliary.Projection.Answer

/-!
# Check all exits against the original two-correction equation

In particular a proper restriction must be proper on the product,
even when one factor is trivial. All equalities use the input
permutations, and all unit quantifiers use the input algebras.
-/

noncomputable section

namespace GI.Verification.ProjectionAudit

open GI.Auxiliary.Projection
open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

def raw (A : Side F G V) (B : Side F H V) (x y : V) : Set (G × H) :=
  {z | ∃ u : A.coeffˣ, ∃ v : B.coeffˣ,
    v.val.val.unop ((B.action z.2).val.unop
      (u.val.val.unop ((A.action z.1).val.unop x))) = y}

variable [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
variable {p k m j : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F A.coeff) (c : Basis (Fin j) F B.coeff)
variable (hl : listGroup l = ⊤) (hr : listGroup r = ⊤)
variable (h : Cross A.operators B.operators) (x y : V)

include h in
omit [Finite (RowEnd F V)] in
theorem specified (g : G) (z : H) :
    (Side.request d b a c x y g z).isSome ↔ (g,z) ∈ raw A B x y :=
  Side.request_iff h d b a c x y g z

def Smaller (S T : Set (G × H)) := S ⊆ T ∧ T ≠ Set.univ ∧ TernaryClosed T

def Exit : Outcome A B x y l r n → Prop
  | .empty _ => raw A B x y = ∅
  | .left t => Smaller (raw A B x y) (Prod.fst ⁻¹' t.restriction)
  | .right t => Smaller (raw A B x y) (Prod.snd ⁻¹' t.restriction)
  | .common q =>
    q.stage.U = space q.stage.D x ∧ q.stage.U = space q.stage.E x ∧
    (∀ g z, (∃ u, (g,u) ∈ A.allowed q.stage.U) ∧ (∃ v, (z,v) ∈ B.allowed q.stage.W)) ∧
    (∀ g z, (g,z) ∈ raw A B x y ↔
     ∃ (u : A.coeffˣ) (v : B.coeffˣ), (g,u) ∈ A.allowed q.stage.U ∧
       (z,v) ∈ B.allowed q.stage.W ∧ v.val.val.unop ((B.action z).val.unop
         (u.val.val.unop ((A.action g).val.unop x))) = q.value.val.val.unop x)

omit [DecidableEq F] in
theorem valid (t : Outcome A B x y l r n) : Exit x y t := by
  cases t with
  | empty e => exact e
  | left t =>
    exact t.pull (MonoidHom.fst G H) (fun g => ⟨(g,1),rfl⟩)
      (U := A.solutions B x y) (Set.Subset.refl _)
  | right t =>
    exact t.pull (MonoidHom.snd G H) (fun z => ⟨(1,z),rfl⟩)
      (U := A.solutions B x y) (Set.Subset.refl _)
  | common q => exact ⟨q.spaces.2.1,q.spaces.2.2,q.full,q.exact⟩

theorem checked :
    let out := project d b a c hl hr h x y
    out.2 ≤ 2*n ∧ Exit x y out.1 :=
  ⟨project_bound d b a c hl hr h x y,valid x y _⟩

#print axioms specified
#print axioms checked
#print axioms Side.request_some
#print axioms Side.Lifts.rows_span
#print axioms Stage.stable_after
#print axioms Stage.Live.advance
#print axioms Stage.Live.necessary

end GI.Verification.ProjectionAudit
