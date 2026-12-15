import GIReduce.Bound.Ordinary.Enlarge.Focus.Dispatch

/-!
# Independent audit of paired routing over a trivial initial quotient

The descendant group is arbitrary subject to its polynomial
logarithmic bound. Spell out every outgoing index and the solution
set on the original letters, even when the initial quotient is trivial.
-/

namespace GI.Verification.CompactFocusAudit

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G] {d m s k n a : ℕ}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

theorem dispatch
    (x : Paired d m s k n G Q) (T : Tables.Reduction r d)
    (hd : 5 ≤ d) (ht : T.Correct) (hp : T.Priced)
    (hF : Nat.clog 2 (Nat.card (j.cover.group ⧸ F.kernel)) = 0)
    (hs : Matching.Support c r p j)
    (hs₁ : Matching.Support c r (Input.cube p) j)
    (hs₂ : Matching.Support c r (Input.cube (Input.cube p)) j)
    (hl₁ : Input.Focus.Support F c r (Input.cube p) a)
    (hl₂ : Input.Focus.Support F c r (Input.cube (Input.cube p)) a)
    (hw : x.width ≤ p.eval (Scales.mk d).P j.measure) (hg : GammaHat d G)
    (ha : ∀ i, Nat.card (x.B.fiber i) ≤ a)
    (hq : Nat.clog 2 (Nat.card Q) ≤ (d+2+Nat.clog 2 j.measure)^c.index)
    (hr : Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 (n*n) + a * Nat.clog 2 (n*n) ≤
      (F.maxLog+1) * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1))
    (h : x.sides.labeling.grouped.Independent) (u v : Equiv.Perm (Fin n)) :
    ∃ A : Query (fun y : F.Request c => y.val.Reply) (Answer G),
    ∀ f : ∀ y : F.Request c, y.val.Reply,
      (∀ z, A.run f = some z → z.generators.length ≤ m^2) ∧
      A.localCost f ≤ (Paired.work r p).eval (Scales.mk d).F j.measure ∧
      (A.requests f).length ≤ (Input.linkedCalls r p).eval (Scales.mk d).P j.measure ∧
      (∀ y ∈ A.requests f,
        Nat.clog 2 (Nat.card (y.val.J.cover.denote ⧸ y.val.J.subgroup)) ≤
          (d+2+Nat.clog 2 j.measure)^c.index) ∧
      ((∀ y ∈ A.requests f, y.val.Good (f y)) →
        (GeneratorCoset.interpret (A.run f)).solutions =
          {g | ∀ i w, w ∈ x.B.fiber i →
            u ((x.B.side 0).act w g) = v ((x.B.side 1).act w g)}) := by
  have hz : F.topLog = 0 := hF
  have H : x.FocusOptions F c r p a :=
    ⟨hs,hs₁,hs₂,hl₁,hl₂,hw,hg,ha,fun _ => hq,by rwa [Frame.scale,hz,Nat.zero_add]⟩
  have he := x.test_iff.mpr h
  refine ⟨x.focusDispatch T H he u v,fun f => ?_⟩
  obtain ⟨hw',hc⟩ := x.focusDispatch_priced T H he u v f hd hp
  exact ⟨x.focusDispatch_short T H he u v f,hw',hc,fun y _ => y.property.index hz,
    x.focusDispatch_exact T H he u v f ht hp⟩

#print axioms Input.MovingRows.descend
#print axioms Input.MovingRows.tagFit
#print axioms Input.MovingRows.two_rows
#print axioms Input.MovingRows.marked
#print axioms Input.Mark.combine_exact
#print axioms Input.Marked.raw_length
#print axioms Input.Marked.call_price
#print axioms Input.Marked.correct
#print axioms Input.Marked.priced
#print axioms Paired.focusChoose
#print axioms Paired.focusDispatch
#print axioms Paired.focusDispatch_short
#print axioms Paired.focusDispatch_exact
#print axioms Paired.focusDispatch_priced
#print axioms dispatch

end GI.Verification.CompactFocusAudit
