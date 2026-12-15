import GIReduce.Table.Fixed.Coordinates.Presentations

/-!
# Independent checks of the strategy assembled from simple-group bounds

The full type below spells out the remaining simple-group premise
and the four correctness and price obligations. It uses the strategy
components directly, including the early orbit test and final compressed
list. Its price concerns the uncompressed calculation. A machine still
has to implement the operations, including final compression.

A second check runs the internal finder on an arbitrary promised
alternating quotient. The natural model and its degree are never
supplied as executable data. There is no finder parameter in either
statement.
-/

namespace GI.Verification.PresentationsAudit

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition

def Small (a b : ℕ) : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → ¬ Simple.NaturalAlternating T → ¬ Simple.ProjectiveLinear.{0,0} T →
      Nat.card T ≤ (2 ^ (Nat.clog 2 (d+2) ^ 2)) ^ a ∧
        ∃ l : List T, Subgroup.closure {t | t ∈ l} = ⊤ ∧ l.length ≤ b

variable (p : Parameters) (r : Rates) (k a b : ℕ) (small : Small a b)
  (S : ∀ d, 5 ≤ d → Services p d)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (projection : ∀ d hd, (S d hd).projection.Correct ∧ (S d hd).projection.Priced p.layers)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

def linked : Graph.Strategy :=
  strategyOfPresentations p r k a b small S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩)

theorem answer :
    let M := linked p r k a b small S cut ordinary projection direct
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (Subgroup.closure {g | g ∈ w.body.1})),
      let q := w.hybrid h (M.tables d hd) (S d hd) k
      let l := compressWith w.member q.1
      M.reply w hd h = l ∧
      q.1.length ≤ (w.p + w.x) ^ 2 ∧
      (∀ g, g ∈ Subgroup.closure {z | z ∈ l} ↔
        g ∈ Subgroup.closure {z | z ∈ w.body.1} ∧ ∀ i, w.body.2 (g.2 i) = w.body.2 i) ∧
      (w.FaithfulFirst → l.length ≤ w.p ^ 2) ∧
      q.2 ≤ 1 * 2 ^ (M.work.param * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) *
        (w.encode.length + 2) ^ (4 * M.work.size) := by
  intro M d hd w h q l
  obtain ⟨he,hl⟩ := w.hybrid_exact h (M.tables d hd) (S d hd) k
    (M.tableCorrect d hd) (M.serviceCorrect d hd)
  have hm : listGroup l = w.answer := (w.compress_exact q.1).trans he
  refine ⟨rfl,hl,?_,?_,?_⟩
  · intro g
    change g ∈ listGroup l ↔ _
    rw [hm,Graph.Payload.answer,Subgroup.mem_inf,Graph.Payload.acting,Graph.mem_point_string]
    rfl
  · intro hf
    rw [pow_two]
    exact w.compress_short hf q.1 (show listGroup q.1 ≤ listGroup w.body.1 from he ▸ inf_le_left)
  exact w.hybrid_budget h (M.tables d hd) (S d hd) k hd
    (M.tablePrice d hd) (M.serviceCorrect d hd) (M.servicePrice d hd)

theorem finder {d s : ℕ} {A T : Type} [Group A] [Group T]
    (y : Presentation s d A T) (v : ℕ) (hv : 9 ≤ v)
    (f : T ≃* alternatingGroup (Fin v)) :
    let g := ((Work.search r d).find y).1.g
    ((f (y.project g)).val.supportFinset).card = 3 ∧
      y.search.listed ≤ (d + 2) ^ (2 ^ 780) + (2*s)^4 ∧
      ((Work.search r d).find y).2 =
        Work.units (max 16 (s+1)) d y.search.listed * (max 16 (s+1)) ^ r.operation := by
  intro g
  obtain ⟨j,hj,_,e,ht⟩ := ((Work.search r d).find y).1.triple
  have hje := GI.Alternating.same_degree
    (show 3 ≤ Nat.card (Fin j) by rw [Nat.card_fin]; omega)
    (show 3 ≤ Nat.card (Fin v) by rw [Nat.card_fin]; omega) (e.symm.trans f)
  have hh := GI.Alternating.map_threeCycle
    (show 7 ≤ Nat.card (Fin j) by rw [Nat.card_fin]; omega) hje (e.symm.trans f)
    (e (y.project g)) ht
  rw [MulEquiv.trans_apply,MulEquiv.symm_apply_apply] at hh
  exact ⟨hh.card_supportFinset,y.search.bound,rfl⟩

end GI.Verification.PresentationsAudit

#check GI.strategyOfPresentations
#print axioms GI.strategyOfPresentations
#print axioms GI.payload_of_presentations
#print axioms GI.Verification.PresentationsAudit.answer
#print axioms GI.Verification.PresentationsAudit.finder
#print axioms GI.Tables.Fixed.Recognition.Work.priced
