import GIMachine.Auxiliary.SingleExponential.Central.Native
import GIReduce.Algebra.Finite.Projection
import GIMachine.Quartic.Affine.Factor.Operations
import GIMachine.Quartic.Affine.Nonunit.Find
import GIMachine.Quartic.Affine.Norm.Find
import GIMachine.Quartic.Affine.Norm.Relevant
import GIMachine.Quartic.Affine.Labels.Radix
import Isomorphism.First.Quartic.Ordinary.RowWeight.Arithmetic

/-!
# One generator of the displayed field

Use the ordered relative traces of the supplied basis, with the prime
field as base. A generator over the prime field generates over every
intermediate base as well. Only the prime parts of the small extension
degree are converted from binary to unary.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts.Ground

open Formula First First.Image GI.RAM.Quartic
open First.Quartic.Inflation.Solvable.Multiplicative
open GI.FiniteAlgebra Elimination Module

def generator (L : Ground) := projectedGenerator L.p L.e

theorem generates (L : Ground) (F : Type) [Field F] [Algebra F L.F] :
    Algebra.adjoin F ({L.generator} : Set L.F) = ⊤ := by
  let : Finite L.F := Module.finite_of_finite (ZMod L.p)
  have h := (projectedBasis L.e).adjoin_gen_eq_top
  rw [projectedBasis_gen,Nat.card_eq_fintype_card,ZMod.card] at h
  apply top_unique
  intro x xtop
  clear xtop
  have hx : x ∈ Algebra.adjoin (ZMod L.p) ({L.generator} : Set L.F) := by
    rw [generator,h]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ he => exact Algebra.subset_adjoin he
  | algebraMap c =>
    rw [← ZMod.natCast_zmod_val c,map_natCast]
    exact Subalgebra.natCast_mem _ _
  | add _ _ _ _ hy hz => exact add_mem hy hz
  | mul _ _ _ _ hy hz => exact mul_mem hy hz

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    (h : Nonunit.Visible Γ (fun i => (K i).e))

include h

theorem traceSum {d t : α → ℕ} (hd : Num Γ d) (ht : Num Γ t) (x : ∀ i, (K i).F)
    (hx : Word Γ (fun i => (K i).scalar (x i))) :
    Word Γ (fun i => (K i).scalar (projectSum (K i).p (d i) (t i) (x i))) := by
  have hf := (h.liftFin t).frobenius (fun z => x z.1) (hx.liftFin t)
    ((hd.liftFin t).mul (Num.finIndex Γ t))
  apply (Factor.field_sum h ht (fun i j => x i ^ ((K i).p ^ (d i * j.val))) hf).congr
  intro i
  rw [projectSum,Finset.sum_range]

theorem moved {d t n : α → ℕ} (hd : Num Γ d) (ht : Num Γ t) (hn : Num Γ n) :
    Word Γ (fun i => (K i).scalar (outside (K i).p (d i) (t i) (n i) (K i).e)) := by
  let ys := fun i => (List.finRange (K i).k).map fun j =>
    projectSum (K i).p (d i) (t i) ((K i).e j)
  let q := fun i (y : (K i).F) => decide (y ^ ((K i).p ^ n i) ≠ y)
  let m := fun i => (ys i).length
  have len (i : α) : m i = (K i).k := by simp [m,ys]
  have hm := h.size.congr fun i => (len i).symm
  let j := fun z : Σ i, Fin (m i) => z.2.cast (len z.1)
  let a := h.liftFin m
  have hx := a.entry j (Num.finIndex Γ m)
  let y := fun z : Σ i, Fin (m i) => (ys z.1).get z.2
  have hy : Word (Γ.bindFin m) (fun z => (K z.1).scalar (y z)) := by
    apply (traceSum (K := fun z => K z.1) a (hd.liftFin m) (ht.liftFin m)
      (fun z => (K z.1).e (j z)) hx).congr
    intro z
    simp [y,ys,j]
    rfl
  have hz := a.frobenius y hy (hn.liftFin m)
  have he := Nonunit.is_zero (Γ := Γ.bindFin m) (p := fun z => (K z.1).p)
    (V := fun z => (K z.1).F) (fun z => Coordinates.fromBasis (K z.1).e)
    (fun z => y z ^ ((K z.1).p ^ n z.1) - y z) (sub_row a.prime hz hy)
  exact Norm.findEncoded ys q (fun i => (K i).scalar) (fun _ => 0) h.zero hm hy
    ((bit_not he).congr fun z => by simp only [q,y,decide_eq_true_eq,sub_eq_zero,ne_eq])

theorem visible : Word Γ (fun i => (K i).scalar (K i).generator) := by
  let l := fun i => relevant (K i).k
  let m := fun i => (l i).length
  have hl := Norm.relevant_word h.size
  have hm := Restrict.count_num hl
  have hr := values hl
  have hk := h.size.liftFin m
  have he := GI.Quartic.OrdinaryRAM.Regular.Rows.Weight.valuation hr (Binary.ofNum hk)
    (fun z => (K z.1).positive.ne')
  have hd := Radix.bounded hk (Binary.pow (Binary.ofNum hr) he)
    (fun z => Nat.le_of_dvd (K z.1).positive (Nat.ordProj_dvd _ _))
  have hy := moved (K := fun z => K z.1) (h.liftFin m) hd
    (Atom.Prime.divide hk hd) (Atom.Prime.divide hk hr)
  let f := fun i r => outside (K i).p (r ^ (K i).k.factorization r)
    ((K i).k / (r ^ (K i).k.factorization r)) ((K i).k / r) (K i).e
  apply (Factor.field_sum h hm (fun i j => f i ((l i).get j)) hy).congr
  intro i
  apply congrArg (K i).scalar
  rw [← Fin.sum_ofFn]
  change (List.ofFn (f i ∘ (l i).get)).sum = ∑ r ∈ (K i).k.primeFactors, f i r
  rw [← List.map_ofFn,List.ofFn_get,← List.sum_toFinset _ (show (l i).Nodup from List.nodup_dedup _)]
  simp only [l,relevant,List.toFinset_dedup,Nat.toFinset_factors]

end GI.RAM.Auxiliary.SingleExponential.Lifts.Ground
