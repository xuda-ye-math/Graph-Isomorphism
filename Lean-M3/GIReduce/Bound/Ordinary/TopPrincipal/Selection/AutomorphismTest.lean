import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SmallGroup
import GIReduce.Position.Batches.Transversal

/-!
# Testing the local automorphism kernel on lifted words

Testing equality of automorphisms needs no scan of the abstract
simple group. For each lift generator one commutator is tested for
scalar action. The list is inherited from the actual perfect step.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra.Transport

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

private theorem typed_length (U : Subgroup N.G) (s : List N.G) (hs : listGroup s = U) :
    (asMembers U s hs).length = s.length := by
  rw [asMembers,List.length_map,List.length_attach]

theorem StepSelection.liftGenerators {A : N.Advance K a R} {S : SlotFamily N} {b : ℕ}
    (s : StepSelection A S b) :
    ∀ i, ∃ t : List (S.U i), listGroup t = ⊤ ∧ t.length ≤ Fintype.card P ^ 2 := by
  cases s with
  | abelian => exact fun i => Empty.elim i
  | perfect u he hs h =>
    intro i
    refine ⟨asMembers _ (u.w.factorGens i) (u.w.factorGens_eq i),asMembers_generated _ _ _,?_⟩
    exact (typed_length (u.w.lift i) _ (u.w.factorGens_eq i)).le.trans (u.w.factorGens_length i)

variable {A : N.Packing K a R}

theorem SelectionTrace.liftGenerators {S : SlotFamily N} {b : ℕ} (s : SelectionTrace A S b) :
    ∀ i, ∃ t : List (S.U i), listGroup t = ⊤ ∧ t.length ≤ Fintype.card P ^ 2 := by
  induction s with
  | finish => exact fun i => Empty.elim i
  | prepend he hs L B t u ih =>
    rintro (i | i)
    · exact t.liftGenerators i
    exact ih i

namespace Selection

variable (z : Selection A) (i : z.family.I) (s : List (z.family.U i)) (hs : listGroup s = ⊤)

theorem liftGenerators :
    ∃ t : List (z.family.U i), listGroup t = ⊤ ∧ t.length ≤ Fintype.card P ^ 2 :=
  z.trace.liftGenerators i

def localAutTest (g : z.slotStabilizer i) : Bool :=
  let words : List N.G := s.map (fun x => g.val * x.val * g.val⁻¹ * x.val⁻¹)
  N.adjointFrame.linearTest words

include hs in
theorem localAutTest_iff (g : z.slotStabilizer i) :
    z.localAutTest i s g = true ↔ g ∈ (z.localAut i).ker := by
  rw [localAutTest,N.scalar_test,MonoidHom.mem_ker]
  constructor
  · intro hm
    let q := (z.family.slot i).π
    have ht : Set.EqOn ((z.localAut i g).toMonoidHom.comp q) q {x | x ∈ s} := by
      intro u hu
      change z.localAut i g ((z.family.slot i).π u) = (z.family.slot i).π u
      rw [localAut_apply,← mul_inv_eq_one,← map_inv,← map_mul,(z.family.slot i).kernel]
      exact hm (Subgroup.subset_closure (List.mem_map.mpr ⟨u,hu,rfl⟩))
    apply MulEquiv.ext
    intro x
    obtain ⟨u,rfl⟩ := (z.family.slot i).onto x
    exact MonoidHom.eqOn_closure ht (show u ∈ listGroup s from hs.ge (Subgroup.mem_top _))
  intro he
  apply (Subgroup.closure_le _).mpr
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact (z.localAut_iff i g).mp he u

include hs in
theorem localAut_same (g h : z.slotStabilizer i) :
    z.localAutTest i s (g * h⁻¹) = true ↔ z.localAut i g = z.localAut i h := by
  rw [localAutTest_iff z i s hs,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

end Selection
end GI.Vector.Affine.Frame
