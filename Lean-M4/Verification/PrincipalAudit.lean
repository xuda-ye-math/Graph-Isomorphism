import GIReduce.Vector.Affine.Induced.Power
import GIReduce.Vector.Affine.Cuts.Charge

/-!
# Audit of the principal leaf and the combined affine solver

No solvability or faithfulness hypothesis is made on the linear action.
Only its image is required to have the composition bound. The original
permutation cover is retained through recovery. The final check includes
an arbitrary cocycle on a possibly reducible zero-dimensional module.
-/

noncomputable section

namespace GI.Verification.PrincipalAudit

open GI.Vector.Affine GI.Faithful GI.Faithful.Inflated GI.FiniteAlgebra Transport

variable {p d a k s c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (E : Short.Engine) (H : Simple.ExceptionalAut.{0} d a)
    (hc : E.algorithm.Priced c)

include hc in
theorem leaf (h : N.Envelope k s) (hn : 0 < N.dimension) (hs : N.action.Simple) (v w : N.V) :
    let y := (principal E H k).run N h hn hs v w
    (∀ g, g ∈ answers y.answer ↔ N.action.act g v = w) ∧
    y.charge ≤ projectedCap d s ^ principalExponent a k c :=
  ⟨Set.ext_iff.mp ((principal E H k).run N h hn hs v w).exact,
    principal_priced E H k hc N h hn hs v w⟩

theorem zero_source (h : N.Envelope k s) (hn : 0 < N.dimension) (hs : N.action.Simple) :
    answers ((principal E H k).run N h hn hs 0 0).answer = Set.univ := by
  rw [LinearAnswer.exact]
  exact Set.eq_univ_of_forall (fun g => map_zero _)

theorem primary (h : N.Envelope k s) (hn : 0 < N.dimension) (hs : N.action.Simple)
    (v : N.V) (w : N.G) (g : N.G) (hg : N.action.left g = 1) :
    g*w ∈ answers ((principal E H k).run N h hn hs v (N.action.act w v)).answer := by
  rw [LinearAnswer.exact,Set.mem_ofPred_eq,N.action.act_mul,(N.action.left_eq_one g).mp hg]

def solver (k : ℕ) := (procedures E H (selector d k) (principal E H k)).solver

include hc in
theorem combined (x : Job N) (h : AffineInput N k s) :
    let y := (solver E H k).run s x h
    (∀ g, g ∈ answers y.1.answer ↔ x.f g = x.target) ∧
    (∀ z, y.1.answer = some z → z.generators.length ≤ Fintype.card P ^ 2) ∧
    y.2 ≤ projectedCap d s ^ (7 + max 40 (leafPower a k c (principalExponent a k c))) := by
  intro y
  refine ⟨Set.ext_iff.mp y.1.correct,fun z hz => ?_,?_⟩
  · rw [← Nat.card_eq_fintype_card,sq]
    exact y.1.short z hz
  · exact affine_priced E H (principal E H k) hc (principal_priced E H k hc) s x h

theorem trivial_module (x : Job N) (h : AffineInput N k s) (hz : N.dimension = 0) :
    let y := (solver E H k).run s x h
    answers y.1.answer = Set.univ ∧ y.2 = 0 := by
  have : Subsingleton N.V := not_nontrivial_iff_subsingleton.mp
    (fun he => (N.dimension_pos_iff.mpr he).ne' hz)
  intro y
  refine ⟨y.1.correct.trans (Set.eq_univ_of_forall fun g => Subsingleton.elim _ _),?_⟩
  change (Procedures.solve _ x h).2 = 0
  rw [Procedures.solve,dite_eq_right (by omega : ¬0 < N.dimension)]

#print axioms leaf
#print axioms combined
#print axioms trivial_module

end GI.Verification.PrincipalAudit
