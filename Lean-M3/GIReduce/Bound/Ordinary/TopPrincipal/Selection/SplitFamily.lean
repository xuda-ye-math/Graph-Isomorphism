import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitDegree
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Commuting slots and the dimension over the commutant

A commuting family on the original frame gives commuting matrix
algebras over every common extension. Their dimensions are charged
to the endomorphism algebra over the working field. Taking square
roots bounds the product of the natural module dimensions, including
the case of an empty family.
-/

namespace GI.Vector.Affine.Frame.SlotFamily

open Module TensorProduct GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (A : SlotFamily N) (h : A.Commutes)

include h

theorem change_commute (E : Type) [Field E] [Algebra N.powerBase.K E]
    (i j : A.I) (hij : i ≠ j) {x y : End E (E ⊗[N.powerBase.K] N.V)}
    (hx : x ∈ Algebra.adjoin E (Set.range fun u : A.U i =>
      (FourthPower.change E N.powerBase.representation).act u.val))
    (hy : y ∈ Algebra.adjoin E (Set.range fun u : A.U j =>
      (FourthPower.change E N.powerBase.representation).act u.val)) :
    x * y = y * x := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy
  rintro _ ⟨v,rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
  rintro _ ⟨u,rfl⟩
  let ρ := N.powerBase.representation
  have hu : Commute (ρ.act u.val) (ρ.act v.val) :=
    LinearMap.ext fun w => LinearMap.congr_fun (h i j hij _ u.property _ v.property) w
  exact hu.symm.map (End.baseChangeHom N.powerBase.K E N.V)

variable (he : IsField (N.action.intertwiners ⊤))

include he

theorem degree_weight :
    ∏ i, N.action.slotDegree (A.U i) ≤ N.action.weight ^ 2 := by
  let E := N.powerBase.K
  have hd : finrank E (E ⊗[E] N.V) = N.action.weight := by
    rw [finrank_baseChange]
    exact N.powerBase_dimension he
  have : Nontrivial (E ⊗[E] N.V) :=
    finrank_pos_iff.mp ((N.action.weight_pos he).trans_eq hd.symm)
  choose n f hn heq hi hr using fun i => (A.slot i).split he E
  have : ∀ i, NeZero (n i) := fun i => ⟨(by have := hn i; omega)⟩
  let T (i : A.I) := Matrix (Fin (n i)) (Fin (n i)) E
  let g (i : A.I) : T i →ₐ[E] End E (E ⊗[E] N.V) := (f i).comp Matrix.toLinAlgEquiv'.toAlgHom
  have hm (i : A.I) (x : T i) : g i x ∈ Algebra.adjoin E (Set.range fun u : A.U i =>
      (FourthPower.change E N.powerBase.representation).act u.val) := by
    rw [← hr i]
    exact ⟨Matrix.toLinAlgEquiv' x,rfl⟩
  have hb := Slots.product_bound (B := End E (E ⊗[E] N.V)) E T Finset.univ (fun i _ => g i)
    (fun i _ j _ hij x y => A.change_commute h E i j hij (hm i x) (hm j y))
  have hd' (i : A.I) : finrank E (T i) = N.action.slotDegree (A.U i) := by
    rw [← heq i]
    simp only [T,finrank_matrix,Fintype.card_fin,finrank_self,mul_one,sq]
  simp only [hd',finrank_linearMap,hd,← sq] at hb
  exact hb

theorem product_weight {n : A.I → ℕ} (hn : ∀ i, n i ^ 2 ≤ N.action.slotDegree (A.U i)) :
    ∏ i, n i ≤ N.action.weight := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← Finset.prod_pow]
  exact (Finset.prod_le_prod (fun i _ => hn i)).trans (A.degree_weight h he)

theorem count_weight : Fintype.card A.I ≤ Nat.log 2 N.action.weight := by
  choose n f hn hd hi hr using fun i => (A.slot i).native_matrix he
  have hp := A.product_weight h he (n := n) (fun i => (hd i).le)
  have hc := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hn i)
  apply Nat.le_log_of_pow_le (by decide)
  simpa only [Finset.prod_const,Finset.card_univ] using hc.trans hp

end GI.Vector.Affine.Frame.SlotFamily
