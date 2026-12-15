import GIReduce.Position.Batches.Dispatch

/-!
# Product-coset assembly after a deterministic alignment scan

For every coset of the cut kernel, run the two-copy alignment test on
each listed batch element until it succeeds. Only a successful scan
needs the independent product answer and at most one further
intersection. The final merge handles empty transporters as well.
-/

noncomputable section

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport WreathAction Coupling Module

universe v

variable {F H V C L T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [DecidableEq X] [Fintype X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) (r : H → L)
  {B B' : Finset X} (ψ : T →* A.Y B) (hw : Function.Injective w)
  (hy : A.Y B ≤ (slots w).lock B)
  [DecidableEq F] {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (e : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) (ms : List (withinBatch w B))
  (hx : rowSpan F rs = A.space x B) (ht : rowSpan F ts = A.space y B')
  (solve : A.space x B → Option (GeneratorCoset (A.Eligible x B × T)))

def program (q : GeneratorCoset L) : Query (Pair.Reply (H := H)) (Option (GeneratorCoset L)) :=
  match h : D.firstAlignment e a b rs ts ms (η q.rep) with
  | none => .done none
  | some (l,_u) =>
    let hz := D.firstAlignment_some e a b rs ts ms (η q.rep) hx ht h
    A.joinProduct x η r ψ q l hw hy (solve (A.goal x y η q l hz))

variable (service : ∀ p : Pair H, p.Reply) (hr : Function.LeftInverse r η)
  (hb : B ∈ A.batches) (hm : ∀ l, l ∈ ms)
  (hs : ∀ z g v, (g,v) ∈ answers (solve z) ↔
    (E B).passes (A.source x B) z g (A.combined ψ v) ((E B).extraFor (trim w B) t A.scheme))

include hr hb hm hs in
theorem program_correct (q : GeneratorCoset L) (h : A.Split η ψ q B') :
    answers ((A.program x y η r ψ hw hy e a b rs ts ms hx ht solve q).run service) =
      q.solutions ∩ A.cell x y E η B B' := by
  rw [program]
  split
  next hn => exact (A.scan_failure x y E η ψ q h e a b rs ts ms hm hx ht hn).symm
  next l u h₀ =>
    have hz := D.firstAlignment_some e a b rs ts ms (η q.rep) hx ht h₀
    exact A.joinProduct_correct x y E η r ψ q l hz service hr hb h hw hy _ (hs _)

theorem program_count (q : GeneratorCoset L) :
    ((A.program x y η r ψ hw hy e a b rs ts ms hx ht solve q).requests service).length ≤ 1 := by
  rw [program]
  split
  · exact Nat.zero_le _
  · exact A.joinProduct_count _ _ _ _ _ _ _ _ _ _

end GI.Position.Batches.Family
