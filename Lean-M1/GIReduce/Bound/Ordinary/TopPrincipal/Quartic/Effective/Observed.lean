import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Projectors
import GIReduce.Bound.Ordinary.Elementary.Coordinates.Chart

/-!
# The comparison observed at a numbered chart entry

After the label action has been checked, the entry tests one equality.
The program takes the embedded matrix units and the fixed line
projector matrices, together with two vectors in the ambient basis.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F X J R : Type} {I : X ⊕ J → Type}
    [∀ i, DecidableEq (I i)] [Zero F] [One F]

def localRows (p : ∀ j, Four (I (.inr j)) → Four (I (.inr j)) → F) :
    ∀ i, Four (I i) → Four (I i) → F
  | .inl _ => fun r c => if c = r then 1 else 0
  | .inr j => p j

def Input.observe [DecidableEq R] [Neg F] (D : Input F (X ⊕ J) R I)
    (p : ∀ j, Four (I (.inr j)) → Four (I (.inr j)) → F) (v w : R → F) : Plan F (Option Bool) :=
  D.compare D.output (assemble (localRows (I := I) p)) v w

end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame Decompose.Effective
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {X J : Type} {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {π : N.G →* Equiv.Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]
    (hk : Fintype.card (scheme S L).family.I ≤ N.dimension ^ 132)
    (j : Fin (Fintype.card (scheme S L).family.I))
    {R : Type} [Fintype R] [DecidableEq R] [DecidableEq F] {I : X ⊕ J → Type}
    [∀ i, DecidableEq (I i)] [Fintype (∀ i, I i)]
    (D : Input F (X ⊕ J) R I) (a : Basis R F (F ⊗[N.powerBase.K] N.V))
    (b : ∀ i, Basis (I i) F (V i)) (h : D.Valid S a b)
    (M : ∀ s, Four (I (.inr s)) → Four (I (.inr s)) → F)
    (hM : ∀ s r c, M s r c = (fourBasis (b (.inr s))).repr
      (retained S L ((scheme S L).family.numbering j) (.inr s)
        (fourBasis (b (.inr s)) c)) r)

include hM in
omit [DecidableEq F] [Fintype (∀ i, I i)] in
theorem local_rows : MatrixRows b (fun i => fourBasis (b i))
    (retained S L ((scheme S L).family.numbering j)) (localRows (I := I) M) := by
  intro i r c
  cases i with
  | inl i =>
    change (if c = r then (1 : F) else 0) = (fourBasis (b (.inl i))).repr (fourBasis (b (.inl i)) c) r
    rw [Basis.repr_self,Finsupp.single_apply]
    by_cases hrc : r = c
    · subst c
      rfl
    · simp only [ite_eq_right hrc, ite_eq_right (Ne.symm hrc)]
  | inr i => exact hM i r c

include h hM in
theorem observed_read (x y : N.V) :
    let ans := (D.observe M (a.repr ((1 : F) ⊗ₜ[N.powerBase.K] x))
      (a.repr ((1 : F) ⊗ₜ[N.powerBase.K] y))).run arithmetic
    let A := (scheme S L).family.chartOver hk
    ans ≠ none ∧ (ans = some true ↔ A.read j x = A.read j y) := by
  exact retained_compare S L _ D a b h _ (local_rows S L j b M hM)
    ((1 : F) ⊗ₜ[N.powerBase.K] x) ((1 : F) ⊗ₜ[N.powerBase.K] y)

include h hM in
theorem observed_entry (x : N.VectorPair) (i : Fin (Fintype.card (scheme S L).family.I))
    (g : N.G) :
    let A := (scheme S L).family.chartOver hk
    g ∈ A.entries x i j ↔ A.labels.act i g = j ∧
      (D.observe M (a.repr ((1 : F) ⊗ₜ[N.powerBase.K] (N.action.act g x.source)))
        (a.repr ((1 : F) ⊗ₜ[N.powerBase.K] x.target))).run arithmetic = some true :=
  and_congr_right fun _ => (observed_read S L hk j D a b h M hM _ _).2.symm

end GI.Vector.Coordinates.Join.Quartic
