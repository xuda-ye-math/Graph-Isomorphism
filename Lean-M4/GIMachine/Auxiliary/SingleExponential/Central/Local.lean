import GIMachine.Auxiliary.SingleExponential.Central.Node

/-!
# Local lifts and their scalar test

Choose the spare pair among the first six letters. The normalized
lift is a commutator of the two queried matrices. The action of a
kernel element on the first basis vector determines its coefficient,
so the sign is tested without a matrix equality oracle.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open scoped commutatorElement

namespace Input

variable (q : Input)

theorem kernel_factor (z : q.D.p.ker) : q.factor z.val = Matrices.coefficient q.ρ q.one z := by
  refine (scaled q.x.basis _ _ _ (q.x.basis.ne_zero q.first) _
    (Matrices.pushes q.ρ q.one z (q.x.basis q.first))).trans ?_
  rw [basis_lead,mul_one]

theorem kernel_test (z : q.D.p.ker) :
    (q.factor z.val).val - 1 = 0 ↔ q.D.χ z = 1 := by
  rw [sub_eq_zero,← Units.val_one (α := q.K.F),Units.val_inj,q.kernel_factor]
  exact inv_eq_one.symm

end Input

namespace Node.Branch

variable (b : Branch)

abbrev L := b.u.layer

def point (r : Fin (b.u.n - 2)) : b.L.Points :=
  ⟨⟨r.val+2,by change r.val + 2 < b.u.n; have := r.isLt; omega⟩,
    fun h => by have e : r.val+2 = 0 := congrArg Fin.val h; omega,
    fun h => by have e : r.val+2 = 1 := congrArg Fin.val h; omega⟩

theorem points (t : b.L.Points) : ∃ r, b.point r = t := by
  have h₀ : t.val.val ≠ 0 := fun h => t.property.1 (Fin.ext h)
  have h₁ : t.val.val ≠ 1 := fun h => t.property.2 (Fin.ext h)
  have ht : t.val.val < b.u.n := t.val.isLt
  exact ⟨⟨t.val.val - 2,by omega⟩,Subtype.ext (Fin.ext (Nat.sub_add_cancel (by omega)))⟩

def fixed (j : ℕ) (hj : j < 4) := b.point ⟨j,by have := b.u.large; omega⟩

theorem pair : b.fixed 0 (by decide) ≠ b.fixed 1 (by decide) := fun h =>
  (by decide : (2 : ℕ) ≠ 3) (congrArg (fun t : b.L.Points => t.val.val) h)

def spare (t : b.L.Points) : Spare b.L.a b.L.b where
  left := if t.val.val = 2 then b.fixed 1 (by decide) else b.fixed 0 (by decide)
  right := if t.val.val = 4 then b.fixed 3 (by decide) else b.fixed 2 (by decide)
  ne := by
    split_ifs <;> intro h <;> have e := congrArg (fun t : b.L.Points => t.val.val) h <;>
      simp [fixed,point] at e

theorem avoids (t : b.L.Points) : (b.spare t).Avoids t := by
  constructor <;> simp only [spare] <;> split <;> intro h <;>
    have e := congrArg (fun x : b.L.Points => x.val.val) h <;>
    simp only [fixed,point] at e <;> omega

abbrev factor (i : b.u.Index) := b.L.factor b.p.q.D b.p.f i

abbrev lifted (i : b.u.Index) (g : b.L.T) :=
  b.p.q.sectionAt (b.p.f (b.L.embed i g))

theorem normalized (i : b.u.Index) (t : b.L.Points) :
    ⁅b.lifted i ((b.spare t).double b.L.distinct),b.lifted i (cycle b.L.distinct t)⁆ =
      (b.factor i).x t :=
  (b.factor i).normal.eval t (b.spare t) (b.avoids t) _ _ rfl rfl

theorem defect (i : b.u.Index) :
    ((b.factor i).x (b.fixed 0 (by decide)) * (b.factor i).x (b.fixed 1 (by decide))) ^ 2 =
      (b.factor i).defect.val :=
  (b.factor i).pair _ _ b.pair

end Node.Branch

end GI.RAM.Auxiliary.SingleExponential.Lifts
