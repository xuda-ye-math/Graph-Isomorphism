import Isomorphism.First.Alternative.Candidate.Source.Registered

/-!
# Linked source blocks with an arbitrary priced graph strategy

The raw table kernel refers only to the strategy's table family.
The public program is insensitive to the choice of the faithful
proofs and to the parameters used for its analysis.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.GraphCost GI.Graph.Rooted Candidate.Source

variable {k : ℕ} {M : Strategy}

private theorem packet {deg A b : ℕ} (hd : 40 ≤ deg) {body : RAM.Block}
    (root : Solves (Rooted.channel deg hd) body A b)
    (K : Frame.Kernel deg k M.tables) (E : Candidate.Expansion k M) (e : ℕ) :
    let I := Frame.Kernel.service (M := M) K hd E e
    let C := combinedC (4865+A) I.C I.b * 2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (b+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (packetProgram deg k body K.code E.body) G H input (Budget C I.a t n d) := by
  have hdeg : 31 ≤ (Rooted.channel deg hd).degree := by change 31 ≤ deg; omega
  obtain ⟨ha,hb⟩ := Controller.ofRooted_prices hdeg root
  rw [← ha,← hb]
  exact Frame.Kernel.public_program (M := M) K hd E e (Controller.ofRooted hdeg root)

private theorem kernel (K : Frame.Kernel 40 k M.tables) (E : Candidate.Expansion k M)
    (e : ℕ) :
    let I := Frame.Kernel.service (M := M) K le_rfl E e
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (kernelProgram k K.code E.body) G H input (Budget C I.a t n d) :=
  packet le_rfl (body_solves le_rfl) K E e

private theorem raw (K : Frame.Resolve.RawKernel 40 k M.tables)
    (E : Candidate.Expansion k M) (e : ℕ) :
    let I := Frame.Kernel.service (M := M) K.actual le_rfl E e
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (rawProgram k K.code E.body) G H input (Budget C I.a t n d) :=
  kernel K.actual E e

variable (K : Frame.Resolve.RawKernel 40 k M.tables)
    (S : Algorithm k M) (e : ℕ)

theorem bound :
    let I := Frame.Kernel.service (M := M) K.actual le_rfl S.expansion e
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (blocksProgram k K.code S.code) G H input (Budget C I.a t n d) := by
  unfold blocksProgram
  rw [← S.compiled.1]
  exact raw K S.expansion e

include K S e in
theorem uniform : UniformGI :=
  Frame.Kernel.uniform (M := M) K.actual le_rfl S.expansion e (controller le_rfl)

end GI.Graph.FirstPlans.Alternative.Promoted
