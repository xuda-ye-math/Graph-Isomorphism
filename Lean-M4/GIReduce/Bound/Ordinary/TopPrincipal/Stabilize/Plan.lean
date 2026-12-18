import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Model
import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Labels

/-!
# Instantiating the reached stabilizer plans

A single family of projections is used for every source and target
on the final child. Its coordinate spaces inherit their dimension
bound from surjectivity on the extended fourth tensor. The auxiliary
service handles only span tests on the mixed batches.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Vector.Affine.Frame.Coordinate GI.Simple
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {aut : ExceptionalAut.{0} d a} {u : Monomial}

def planPrice (u : Monomial) (b : ℕ) := u.plus (cellPrice u b)

abbrev Models (F : Frame j) (hd : 5 ≤ d) (k : ℕ)
    (aut : ExceptionalAut.{0} d a) (R : ℕ) (u : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension),
    Model (lastChain aut R x t hn).packed (u.eval (Scales.mk d).F j.measure)

variable (main : GI.CFSG.Factors) (aux : SpanService) (b : ℕ)

def modelPlan (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R}
    (M : Model B (u.eval (Scales.mk d).F j.measure)) :
    Chart.Plan C.child ((planPrice u b).eval (Scales.mk d).F j.measure) where
  chart := M.family.chartOver M.count
  setup := M.setup
  limit := M.setup_le.trans ((Nat.le_add_right _ _).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)))
  localSolve q i :=
    let D := M.label i
    let h := M.family.dim_over i C.simple C.positive
    let z := localCell x t C D.formal D.assign D.letters D.index M.basis
      (aux M.basis) main u b M.degree_le h q
    ⟨z.reply,z.exact,z.short,z.work,z.bound.trans ((Nat.le_add_left _ _).trans
      (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)))⟩

def useModels (M : Models F hd k aut R u) : Stabilizers F hd k aut R (planPrice u b) :=
  fun x t hn => modelPlan main aux b x t (lastChain aut R x t hn).last (M x t hn)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
