import Isomorphism.LogSquared.ExplicitWhole
import GIMachine.Window.LogSquared.Plain

/-!
# Uniform exponents for the three external operations

One fixed pair of short programs serves every visible degree and
all three tags. Only those two programs have machine guarantees here.
The ordinary dialogue, plain projection and all remaining conversions
still need their own implementations.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Window
open GI.RAM GI.RAM.LogSquaredWindow
open GI.LogSquared.Exact (params passes cutA cutB wholeA wholeB)

theorem exact_calls {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (main : GI.CFSG) (ports : Stacks.Ports) (k : ℕ) (c : Rules) (e a b m u i l : ℕ) :
    ∃ (B : Cyclic.Block) (layerCode : Program) (w v : ℕ)
      (D : Direct (cutoff (params c e w v).domains)) (leafCode : Program) (α β : ℕ),
    OnLayer ports B layerCode ∧
    ∀ d (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (U : Cyclic.Plain d c.index),
    A.Correct → GI.LogSquared.Exact.Priced A a b m u →
    ∀ hu : U.Correct, U.Priced i l →
    let S := Cyclic.Plain.extend B U e hu
    let T := passes (i := w) (l := v) hd A e S
    Live k (Pass.join T hd) D leafCode ∧
    ∀ {s : ℕ} {K : Cover (Fin s)} (hc : GammaHat d K.denote) (q : Request K),
      Complete K q.solutions (result T D main hd hc q) ∧
      charge T D main hd hc q ≤ LogSquaredBudget α β (size d K q) d := by
  obtain ⟨B,L,hL⟩ := cyclic h ports
  let w := (i+(0+0)*l)+((0+0)+(0+B.fee))
  let v := (0+(13+2+1)*l)+((1+e)+(1+0)+1)+1
  obtain ⟨D,R,hR⟩ := uniform h k c e a b m u w v
  let ℓ := wholeB c b m v e
  let α := Whole.priceA (params c e w v) (cutA c a b e) (wholeA c a m w v e) ℓ D.fee
  let β := Whole.priceB (params c e w v) (cutB c b m e) (2*m) (2*u) ℓ m
  refine ⟨B,L,w,v,D,R,Matching.totalA Matching.rates α,
    Matching.totalB Matching.rates (Matching.packetPower 1) (13*β),hL,?_⟩
  intro d hd A U ha hw hu hp
  let S := Cyclic.Plain.extend B U e hu
  have hs := Cyclic.Plain.correct B U hu e
  have ht := Cyclic.Plain.priced B U hu e hp
  refine ⟨(hR d hd A S ha hw hs ht).1,?_⟩
  intro s K hc q
  exact from_passes _ D (GI.LogSquared.Exact.priced hd A e S hw hs ht)
    (GI.LogSquared.Exact.correct hd A e S ha hs) main hd hc q

end GI.LogSquared.Explicit
end
