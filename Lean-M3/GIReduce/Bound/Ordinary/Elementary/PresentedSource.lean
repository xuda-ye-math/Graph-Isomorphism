import GITheory.FPT.Classification
import GITheory.FPT.Ledger
import GIReduce.Bound.Ordinary.Elementary.Copies
import GIReduce.Bound.Ordinary.Elementary.SlotBound

/-!
# Degree-bounded permutation sources

Bundle the witness separately from the representation. This allows
the graph reduction to retain an upper bound on the permutation
degree as the group and module of a vector request change.
-/

noncomputable section

namespace GI.Vector.Source

open GI.FiniteAlgebra GI.Simple

variable {p : ℕ} [Fact p.Prime] {D E V W : Type} [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

structure Presented (ρ : LinearRight (ZMod p) D V) (n : ℕ) where
  H : Type
  [group : Group H]
  X : Type
  [finite : Finite X]
  π : H →* Equiv.Perm X
  faithful : Function.Injective π
  degree : Nat.card X ≤ n
  origin : Origin H ρ

attribute [instance] Presented.group Presented.finite

namespace Presented

variable {ρ : LinearRight (ZMod p) D V} {n : ℕ} (S : Presented ρ n)

def enlarge {m : ℕ} (h : n ≤ m) : Presented ρ m where
  H := S.H
  X := S.X
  π := S.π
  faithful := S.faithful
  degree := S.degree.trans h
  origin := S.origin

def applyTo (σ : LinearRight (ZMod p) E W) (o : Origin S.H σ) : Presented σ n where
  H := S.H
  X := S.X
  π := S.π
  faithful := S.faithful
  degree := S.degree
  origin := o

def sub (σ : LinearRight (ZMod p) E W) (f : E →* D) (e : W →ₗ[ZMod p] V)
    (hi : Function.Injective e) (he : ∀ g w, ρ.act (f g) (e w) = e (σ.act g w)) :
    Presented σ n :=
  S.applyTo σ (S.origin.subsource e σ f hi he)

def quotient (σ : LinearRight (ZMod p) E W) (f : E →* D) (q : V →ₗ[ZMod p] W)
    (hs : Function.Surjective q) (he : ∀ g v, q (ρ.act (f g) v) = σ.act g (q v)) :
    Presented σ n :=
  S.applyTo σ (S.origin.pull σ f q hs he)

def embedded {I : Type} [Finite I] (σ : LinearRight (ZMod p) D W)
    (e : W →ₗ[ZMod p] (I → V)) (hi : Function.Injective e)
    (he : ∀ g w i, e (σ.act g w) i = ρ.act g (e w i)) :
    Presented σ (n * Nat.card I) where
  H := I → S.H
  X := I × S.X
  π := (Origin.copyAction I S.π).toPerm
  faithful := Origin.copy_faithful I S.π S.faithful
  degree := by rw [Nat.card_prod,mul_comm]; exact Nat.mul_le_mul_right _ S.degree
  origin := S.origin.embedded I σ e hi he

include S in
theorem bound [Nontrivial V] {I : Type} [Fintype I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (B : Independent ρ T) (main : GI.CFSG.Factors) :
    ∏ i, minIndex (T i) ≤ n ^ (2*GI.CFSG.Scale.outerPower) :=
  (S.origin.slot_bound_classified S.π S.faithful B main).trans
    (Nat.pow_le_pow_left S.degree _)

end Presented
end GI.Vector.Source
