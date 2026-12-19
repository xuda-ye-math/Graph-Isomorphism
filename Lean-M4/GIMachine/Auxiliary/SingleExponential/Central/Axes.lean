import GIMachine.Auxiliary.SingleExponential.Central.Native
import GITheory.Auxiliary.SingleExponential.Central.Rows

/-!
# Numbered matrix axes

Keep the mathematical tensor indices and their physical numbering
separate. The latter orders the prime basis and therefore fixes all
matrix rows, including the order inside each native coefficient.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

structure Axes (I : Type) where
  size : ℕ
  number : I ≃ Fin size

namespace Axes

variable {I J : Type} (a : Axes I) (b : Axes J)

abbrev unit : Axes Unit := ⟨1,finOneEquiv.symm⟩

abbrev fin (m : ℕ) : Axes (Fin m) := ⟨m,Equiv.refl _⟩

abbrev product : Axes (I × J) :=
  ⟨a.size * b.size,(a.number.prodCongr b.number).trans finProdFinEquiv⟩

abbrev atIndex := a.number.symm

theorem size_eq : a.size = Nat.card I := (Nat.card_fin _).symm.trans
  (Nat.card_congr a.number.symm)

theorem positive [Nonempty I] : 0 < a.size :=
  Fin.pos_iff_nonempty.mpr (Nonempty.map a.number inferInstance)

variable [Fintype I] (K : Ground)

abbrev vectors : Native K where
  V := I → K.F
  m := a.size
  basis := (Pi.basisFun K.F I).reindex a.number

theorem component (v : I → K.F) (j : Fin a.size) :
    (a.vectors K).basis.repr v j = v (a.atIndex j) := by
  simp only [vectors,Basis.repr_reindex_apply,Pi.basisFun_repr,atIndex]

theorem axis [DecidableEq I] (i : I) :
    (a.vectors K).basis (a.number i) = Pi.single i 1 := by
  simp only [vectors,Basis.reindex_apply,Equiv.symm_apply_apply,Pi.basisFun_apply]

variable [DecidableEq I]

abbrev encode (M : GL I K.F) := (a.vectors K).op (Central.Rows.action M)

theorem value (M : GL I K.F) (i j : I) :
    (a.vectors K).basis.repr
      (push ((a.vectors K).basis (a.number i)) (Central.Rows.action M)) (a.number j) = M i j := by
  rw [a.component,a.axis,atIndex,Equiv.symm_apply_apply,Central.Rows.entry]

theorem entry (M : GL I K.F) (i : Fin (a.size * K.k)) (j : Fin a.size) :
    (a.vectors K).basis.repr (push ((a.vectors K).b i) (Central.Rows.action M)) j =
      K.e i.modNat * M (a.atIndex i.divNat) (a.atIndex j) := by
  have he : (a.vectors K).basis i.divNat = Pi.single (a.atIndex i.divNat) 1 := by
    simpa only [atIndex,Equiv.apply_symm_apply] using a.axis K (a.atIndex i.divNat)
  rw [a.component,Native.prime_axis,he]
  change (Central.Rows.action M).val.unop _ _ = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact congrArg (K.e i.modNat * ·) (Central.Rows.entry M _ _)

end Axes

end GI.RAM.Auxiliary.SingleExponential.Lifts
