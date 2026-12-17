import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Selected
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Trace

/-!
# Audit of both direct branches on a restricted module

The tests require no input solver for short packets. They extract
the exact vector equation and the generator bound from the scalar
and retained letter branches. The last test derives an ordinary
engine solely from an upper bound on dimension or selected orders.
-/

namespace GI.Verification.TopOrbitAudit

open GI.Bound GI.Vector.Affine.Frame.Projected GI.FiniteAlgebra.Transport
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

section Local

variable {p d k cap : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (hs : N.action.Simple) (x : N.VectorPair)

omit [DecidableEq P] in
theorem quotient (h : N.Scalars.index ≤ cap) :
    ∃ L, list N cap = some L ∧ L.length ≤ cap ∧
      ∀ g, g ∈ answers (raw x L) ↔ ∀ T : N.action.operators,
        (T.val (N.action.act g x.source) = 0 ↔ T.val x.target = 0) := by
  cases he : list N cap with
  | none => exact False.elim ((excess he).not_ge h)
  | some L =>
    refine ⟨L,rfl,(cover he x.source).1,fun g => ?_⟩
    rw [complete he x,N.projective_mem,Submodule.ext_iff]
    exact forall_congr' fun T => iff_congr (N.action.mem_annihilator _ _)
      (N.action.mem_annihilator _ _)

theorem packets (A : N.LetterCover) (hi : A.index ≤ cap) (hl : A.count ≤ 8*k*d) :
    let z := slotCell A hs x.positive cap k ⟨hi,hl⟩ x (0 : Fin 1) (0 : Fin 1)
    (∀ g, g ∈ answers z.reply.data ↔ N.action.act g x.source = x.target) ∧
      (∀ c, z.reply.data = some c → c.generators.length ≤ Fintype.card P ^ 2) ∧
      z.work ≤ cap * (GI.Vector.Affine.Frame.LetterCover.cap (8*k*d)+1) +
        (N.dimension+1)^30 + 1 := by
  intro z
  refine ⟨?_,fun c hc => ?_,z.bound⟩
  · rw [z.exact]
    exact fun _ => and_iff_right rfl
  simpa only [Nat.card_eq_fintype_card,sq] using z.reply.short c hc

end Local

variable {d a b c k l : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {F : Frame j} (aut : Simple.ExceptionalAut.{0} d a)

theorem small (h : ∀ (x : Call F hd k) (t : Ticket.Top x) (hn : 0 < t.frame.dimension),
    let C := Ticket.lastChain aut (d+2) x t hn
    C.last.child.dimension ≤ (d+2)^l ∨ C.packed.slots = 0 ∨
      ∃ s : GI.Vector.Affine.Frame.Selection C.packed,
        s.bits ≤ b*d + c*Nat.log 2 C.last.child.dimension) :
    Nonempty (Ticket.ReachedPlans F hd k aut (d+2)
      (Projected.priceBoth a l ⟨0,0⟩ ⟨b,2*c⟩)) := by
  refine ⟨Ticket.shortPlans ?_⟩
  intro x t hn he
  rcases h x t hn with hm|hz|⟨s,hs⟩
  · exact he.dimension.not_ge hm
  · exact he.nonempty.ne' hz
  exact (he.selected (Ticket.child_dimension x t _) s).not_ge hs

#print axioms quotient
#print axioms packets
#print axioms small
#print axioms setup_trace
#print axioms overflow
#print axioms scalar_kernel
#print axioms GI.Vector.Affine.Frame.Projected.select
#print axioms Projected.Long.weight
#print axioms Projected.Long.selected
#print axioms Ticket.useLargeModels
#print axioms Ticket.shortPlans
#print axioms Ticket.useSlotModels

end GI.Verification.TopOrbitAudit
