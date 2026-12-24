import GITheory.Auxiliary.SingleExponential.Representation.Labels
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Nat.Log

/-!
# Nonzero binary vectors on distinct equivariant lines

Use one fixed digit string for each orbit and a relation on the universal
domain for the labels within that orbit. The ambient module extends to the
symmetric group. Only the number of orbit digits is label dependent.
-/

namespace GI.Auxiliary.SingleExponential.Representation.Label

open Equiv Coloring

abbrev Coord (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :=
  (Domain X × Domain X) ⊕ Fin n

variable {G X L : Type*} [Group G] [Fintype X] [DecidableEq X] {n : ℕ}

def coordinate (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    Perm X →* Perm (Coord X n) where
  toFun g := sumCongr (prodCongr (Equiv.refl _) (move X g)) (Equiv.refl _)
  map_one' := by apply Perm.ext; rintro (⟨u,v⟩|i) <;> simp
  map_mul' a b := by apply Perm.ext; rintro (⟨u,v⟩|i) <;> simp

theorem coord_card (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    Nat.card (Coord X n) = Nat.card (Domain X)^2 + n := by
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fin,pow_two]

theorem coord_bound (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    Nat.card (Coord X n) ≤ 2^(16006*Fintype.card X) + n := by
  rw [coord_card]
  have := Nat.pow_le_pow_left (domain_card X) 2
  rw [← pow_mul] at this
  exact Nat.add_le_add_right (this.trans_eq (congrArg (2^·) (by omega))) _

variable (ρ : G →* Perm L) (π : G →* Perm X)

noncomputable def digits := Nat.clog 2 (Nat.card (Classes ρ))

theorem has_codes [Finite L] : Nonempty (Classes ρ ↪ (Fin (digits ρ) → Bool)) := by
  let _ := Fintype.ofFinite (Classes ρ)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← Nat.card_eq_fintype_card]
  exact Nat.le_pow_clog (by decide : 1 < 2) _

variable (tag : Classes ρ ↪ (Fin n → Bool))

def lit (x : L) : Coord X n → Prop
  | .inl (u,v) => row ρ π x u v
  | .inr i => tag (ticket ρ x) i = true

theorem lit_act (x : L) (a : G) (p : Coord X n) :
    lit ρ π tag (ρ a x) (coordinate X n (π a) p) ↔ lit ρ π tag x p := by
  rcases p with ⟨u,v⟩|i
  · exact row_act ρ π x u v a
  change tag (ticket ρ (ρ a x)) i = true ↔ _
  rw [ticket_act]
  rfl

theorem lit_some (x : L) : ∃ p, lit ρ π tag x p := by
  obtain ⟨a,ha⟩ := lift ρ x
  obtain ⟨u⟩ := domain_nonempty (X := X)
  exact ⟨.inl (u,move X (π a) u),a,ha,rfl⟩

theorem lit_injective (hπ : Function.Injective π) {x y : L}
    (h : ∀ p, lit ρ π tag x p ↔ lit ρ π tag y p) : x = y := by
  refine distinguish ρ π hπ (tag.injective (funext fun i => ?_))
    (fun u v => (h (.inl (u,v))).mp)
  exact Bool.eq_iff_iff.mpr (h (.inr i))

variable (F : Type*) [Field F]

def moduleAction (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    Perm X →* ((Coord X n → F) ≃ₗ[F] (Coord X n → F)) where
  toFun g := LinearEquiv.funCongrLeft F F (coordinate X n g).symm
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

open scoped Classical in
noncomputable def vector (x : L) : Coord X n → F :=
  fun p => if lit ρ π tag x p then 1 else 0

theorem equivariant (a : G) (x : L) :
    moduleAction F X n (π a) (vector ρ π tag F x) = vector ρ π tag F (ρ a x) := by
  funext p
  obtain ⟨q,rfl⟩ := (coordinate X n (π a)).surjective p
  change vector ρ π tag F x ((coordinate X n (π a)).symm _) = _
  rw [symm_apply_apply]
  by_cases h : lit ρ π tag x q
  · simp [vector,h,(lit_act ρ π tag x a q).mpr h]
  simp [vector,h,mt (lit_act ρ π tag x a q).mp h]

theorem nonzero (x : L) : vector ρ π tag F x ≠ 0 := by
  obtain ⟨p,hp⟩ := lit_some ρ π tag x
  intro h
  simpa [vector,hp] using congrFun h p

theorem distinct (hπ : Function.Injective π) {x y : L} {a : F}
    (h : a • vector ρ π tag F x = vector ρ π tag F y) : x = y ∧ a = 1 := by
  obtain ⟨p,hp⟩ := lit_some ρ π tag y
  have ha : a = 1 := by
    by_cases hx : lit ρ π tag x p
    · simpa [vector,hp,hx] using congrFun h p
    have hh := congrFun h p
    simp [vector,hp,hx] at hh
  rw [ha,one_smul] at h
  refine ⟨lit_injective ρ π tag hπ (fun i => ?_),ha⟩
  have hi := congrFun h i
  by_cases hx : lit ρ π tag x i <;> by_cases hy : lit ρ π tag y i <;>
    simp_all only [vector,ite_true,ite_false,zero_ne_one,one_ne_zero]

end GI.Auxiliary.SingleExponential.Representation.Label
