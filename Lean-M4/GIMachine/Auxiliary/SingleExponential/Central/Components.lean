import GIMachine.Auxiliary.SingleExponential.Central.Cube
import GIMachine.Auxiliary.SingleExponential.Central.Projection
import GITheory.Auxiliary.SingleExponential.Central.Entries
import GITheory.Auxiliary.SingleExponential.Central.Dimension
import GITheory.Group.Height.Sections

/-!
# Coordinates of the extracted alternating power

The tensor basis uses the same order of factors as the orbit routine.
Its size is bounded directly by a fixed power of the input cap.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Central Lifts
open scoped GI.Auxiliary.SingleExponential.Central.Layer

open GI.Height

theorem mass_bound (v : Atom.View) [Finite v.G] : mass v.G ≤ 256 * v.n := by
  rw [mass.subgroup v.act v.faithful]
  apply (mass.permutation _).trans
  rw [Nat.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private abbrev basisType {A : Type} [Group A] (L : Central.Layer A) :
    Fintype L.Basis := inferInstance

private abbrev basisTest {A : Type} [Group A] (L : Central.Layer A) :
    DecidableEq L.Basis := inferInstance

namespace Seed

variable (u : Seed)

/-- Keep the enumeration of the abstract layer even after its index
type becomes definitionally a finite interval. -/
def Basis := u.layer.Basis

instance : Fintype u.Basis := basisType u.layer

instance : DecidableEq u.Basis := basisTest u.layer

instance : Nonempty u.Basis := ⟨fun _ => (fun _ => false,false)⟩

abbrev axes : Axes u.Basis := Cube.axes u.reps.length u.n

theorem cap : u.axes.size ≤ (2 ^ u.v.n) ^ 256 := by
  rw [Axes.size_eq,Basis,u.layer.bits,← pow_mul,Nat.mul_comm u.v.n]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_add_right _ _).trans (u.layer.budget.trans (mass_bound _))

theorem neutral (k : u.layer.K) (i : u.Index) :
    u.permutation k.val i = 1 ↔ u.layer.mode k i = 1 := by
  change _ ↔ u.layer.change k.val i = 1
  rw [u.change_eq]
  exact ⟨fun h => by rw [h,map_one],fun h =>
    (GI.Alternating.conjugation_bijective
      ((by decide : 7 ≤ 1024).trans u.layer.letters)).1 (h.trans (map_one _).symm)⟩

theorem moving (k : u.layer.K) (x y : u.layer.Basis) :
    x = u.layer.motion k y ↔
      ∀ i, x (u.route k.val i) = turning (u.layer.mode k i) (y i) :=
  Tensor.moved (u.route k.val) (fun i => turning (u.layer.mode k i)) x y

def turn (k : u.layer.K) : Equiv.Perm u.Basis := u.layer.motion k

theorem motion_value (F : Type) [Field F] (k : u.layer.K) (x y : u.Basis) :
    u.layer.permutation F k x y =
      if x = u.turn k y then 1 else 0 :=
  Tensor.permuted F (u.turn k) x y

end Seed

end GI.RAM.Auxiliary.SingleExponential.Layers
