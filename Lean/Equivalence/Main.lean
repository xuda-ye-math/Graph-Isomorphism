module

public import Equivalence.Classification
public import Integration.LogSquared.Main
public import Verification.GlobalAudit

/-!
# The graph theorem with the classification input supplied

The graph library retains its modular statement with an explicit
classification input. The theorem here applies it to the closed proof
from AxiomMath and derives both time accounts for the same program.
-/

set_option autoImplicit false

namespace GI.Equivalence

open GI.LogSquared GI.Verification.GlobalAudit

/-- One finite deterministic program works for every legal graph pair.
The witness and both automorphism groups, the actual-degree guarantee,
the advertised positive-degree bound and the independent bit recount
all refer to this one program and the same two absolute constants. -/
public theorem graph_isomorphism :
    ∃ (p : RAM.Program) (a b : ℕ),
      FullBound p a b ∧ Measured p a b ∧
      Advertised p a b ∧ LogSquared.PolynomialWindow p a b ∧
      Literal p a b ∧ Recount.Recounted p a b ∧
      Recount.Receipt p (fun n d => 2^(a * (Nat.clog 2 (d+2))^2) * (n+2)^b) := by
  obtain ⟨p, a, b, hp, hm⟩ := GI.log_squared_full_joint_of_cfsg classification
  obtain ⟨ha, hw⟩ := ranges hp
  exact ⟨p, a, b, hp, hm, ha, hw, literal_iff.mp hp, (Recount.recount_iff p a b).mp hp,
    Recount.squared hp⟩

end GI.Equivalence
