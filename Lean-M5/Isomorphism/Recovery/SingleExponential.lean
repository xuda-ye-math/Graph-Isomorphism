import Isomorphism.Recovery.Batch
import Isomorphism.SingleExponential.OfCFSG

/-!
# Instantiation with the checked single-exponential witness program

This supplies the actual isolated executions for the full recovery batch.
It does not yet combine them into one execution.
-/

namespace GI.Recovery

theorem single_exponential_batch_of_cfsg (h : GI.CFSG) :
    ∃ p a b, ∀ n d (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H → DegreeBound G d → DegreeBound H d →
      PricedBatch p G H r s (2^(a*d) * (n+2)^b) := by
  obtain ⟨p,a,b,solve⟩ := single_exponential_explicit_of_cfsg h
  refine ⟨p,a,a*3+3*b+3,?_⟩
  intro n d G H r s hr hs hg hh
  have box : OnBox p n d (2^(a*(d+3)) * (4*n+1+2)^b) := by
    intro k hk A B w hA hB enc
    exact enlarge (solve k _ A B w hA hB enc)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hk 2) _))
  obtain ⟨z,hz⟩ := box.batch hr hs hg hh
  exact ⟨_,z,LogSquaredBudget.single_batch _ _ _ _,hz⟩

end GI.Recovery
