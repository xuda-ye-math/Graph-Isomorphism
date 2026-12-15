import GIMachine.Window.Direct

/-!
# A fixed polynomial in W for the direct branch

Both the answer and the correctness statement below use only the
visible permutations in the local packet. The same program works
for all degree thresholds k, with k affecting only the exponent.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

theorem direct_scaled :
    ∃ (p : Program) (C c : ℕ), 0 < C ∧ ∀ k d (x : Input d),
      5 ≤ d → x.degree ≤ ceiling d k →
      ∃ r : x.Reply, x.Good r ∧ RunsIn p x.payload.encode (x.encodeReply r)
        (C * (Scales.mk d).W^(exponent k c 0 * 120)) := by
  obtain ⟨p,C,hC,hr⟩ := direct_exact
  obtain ⟨c,hc⟩ := Bridge.priced
  refine ⟨p,C,c,hC,fun k d x hd hs => ?_⟩
  obtain ⟨he,hu⟩ := hr 0 d x
  have ht := GI.Faithful.Window.priced Bridge.algorithm 0 x hc hd hs
  rw [pow_mul]
  exact ⟨_,he,hu.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))⟩

theorem direct_visible :
    ∃ (p : Program) (C c : ℕ), 0 < C ∧ ∀ k d (x : Input d),
      5 ≤ d → x.degree ≤ ceiling d k →
      ∃ r : Option (GeneratorCoset (Table x.degree)),
        (GeneratorCoset.interpret r).solutions = x.payload.lifts ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        RunsIn p x.payload.encode ((Payload.cosetCodec x.degree).option.put r)
          (C * (Scales.mk d).W^(exponent k c 0 * 120)) := by
  obtain ⟨p,C,c,hC,hr⟩ := direct_scaled
  refine ⟨p,C,c,hC,fun k d x hd hs => ?_⟩
  obtain ⟨r,hg,hu⟩ := hr k d x hd hs
  refine ⟨x.numberedReply r,x.visible_reply r hg,?_,hu⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project,List.length_map]
  exact hg.2 a ha

end GI.RAM.Window
