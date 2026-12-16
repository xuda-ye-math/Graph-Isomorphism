import GIReduce.Table.Fixed.Prefix.Graph

/-!
# Checking the linked strategy using the radical

The strategy receives only an order inequality on automorphisms of
the remaining simple groups and the four residual services. The price
concerns the raw graph procedure. Compression is checked for exactness
and output length. A machine implementation would still have to realize
the charges and to pay for the final compression.
-/

namespace GI.Verification.PrefixAudit

open GI.Faithful GI.Tables GI.Tables.Fixed

def Orders (a : ℕ) : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → ¬ Simple.NaturalAlternating T → ¬ Simple.ProjectiveLinear.{0,0} T →
      Nat.card (MulAut T) ≤ (2 ^ (Nat.clog 2 (d+2) ^ 2)) ^ a

variable (p : Parameters) (r : Rates) (k a : ℕ) (bound : Orders a)
  (S : ∀ d, 5 ≤ d → Remaining p d)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (projection : ∀ d hd, (S d hd).projection.Correct ∧ (S d hd).projection.Priced p.layers)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

def linked : Graph.Strategy :=
  strategyOfRadical p r k a bound S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩)

theorem answer :
    let M := linked p r k a bound S cut ordinary projection direct
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (Subgroup.closure {g | g ∈ w.body.1})),
      let q := w.hybrid h (M.tables d hd) ((S d hd).extend r.operation) k
      let l := compressWith w.member q.1
      M.reply w hd h = l ∧
      q.1.length ≤ (w.p + w.x) ^ 2 ∧
      (∀ g, g ∈ Subgroup.closure {z | z ∈ l} ↔
        g ∈ Subgroup.closure {z | z ∈ w.body.1} ∧ ∀ i, w.body.2 (g.2 i) = w.body.2 i) ∧
      (w.FaithfulFirst → l.length ≤ w.p ^ 2) ∧
      q.2 ≤ 1 * 2 ^ (M.work.param * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) *
        (w.encode.length + 2) ^ (4 * M.work.size) := by
  intro M d hd w h q l
  obtain ⟨he,hl⟩ := w.hybrid_exact h (M.tables d hd) ((S d hd).extend r.operation) k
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
  exact w.hybrid_budget h (M.tables d hd) ((S d hd).extend r.operation) k hd
    (M.tablePrice d hd) (M.serviceCorrect d hd) (M.servicePrice d hd)

theorem unreduced_bounds (d : ℕ) (hd : 5 ≤ d) :
    let M := linked p r k a bound S cut ordinary projection direct
    M.params.domains = p.domains ∧ M.params.fallback = p.fallback ∧
      M.params.first.calls = p.first.calls ∧ M.params.second.bits = p.second.bits ∧
      M.params.index = p.index ∧ (M.services d hd).Correct :=
  ⟨rfl,rfl,rfl,rfl,rfl, (linked p r k a bound S cut ordinary projection direct).serviceCorrect d hd⟩

end GI.Verification.PrefixAudit

#print axioms GI.Verification.PrefixAudit.answer
#print axioms GI.Verification.PrefixAudit.unreduced_bounds
#print axioms GI.Tables.Fixed.Prefix.service_correct
#print axioms GI.Tables.Fixed.Prefix.service_priced
