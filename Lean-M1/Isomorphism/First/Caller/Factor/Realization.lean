import Isomorphism.First.Caller.Factor.Interface
import GIMachine.First.Factor.Program
import GIMachine.First.Factor.Transport.Projection

/-!
# Compiled preimage computation for the first normal factor

The numbered packet determines the complete output, including the
order of the compressed generators for each subgroup. No choice of
representatives can change the downstream request trace.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.Tables GI.RAM

variable {G : Type} [Group G] {d a s : ℕ}
    (y : Fixed.Task d a s G) (F : Fixed.First y.image) (c : Cells G y.b)

def factorData : First.Factor.Data := ⟨packet y.base y.action c,F.gens.map y.image.P.subtype⟩

theorem factor_lower :
    factorList y (y.first F).lower = (factorData y F c).showList [] :=
  congrArg (Tables.Packet.columnCodec s y.b).list.put
    (First.Factor.generators_eq y.projection [])

theorem factor_upper :
    factorList y (y.first F).upper = (factorData y F c).showList (factorData y F c).ys :=
  congrArg (Tables.Packet.columnCodec s y.b).list.put
    (First.Factor.generators_eq y.projection F.gens)

theorem factor_output :
    (factorData y F c).output = factorOutput y F c := by
  rw [factorOutput,factor_lower y F c,factor_upper y F c]
  rfl

theorem factor_exists : Nonempty FactorRoutine := by
  obtain ⟨P,A,b,run⟩ := First.Factor.Data.program
  refine ⟨P,A,b,?_⟩
  intro k G g d a s y F c x hx
  have h := run k (factorData y F c) x hx
  rw [factor_output] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

noncomputable def factorRoutine : FactorRoutine := Classical.choice factor_exists

end GI.Graph.FirstPlans.Frame.Layers
