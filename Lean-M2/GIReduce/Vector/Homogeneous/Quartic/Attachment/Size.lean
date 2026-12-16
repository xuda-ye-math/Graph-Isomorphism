import GIReduce.Vector.Homogeneous.Quartic.Attachment.Action

/-!
# Lengths of intermediate lists on arbitrary transcripts

The table reply and the paired intersection reply are both compressed
before lifting. The list bounds below concern the intermediate objects
before their final sifts, including the full denominator copies.
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

namespace Roster

open GI.Service

variable {S} (B : S.Roster) [DecidableEq I] {V X : Type} [Group V]
    [Fintype X] [DecidableEq X] (f : V →* S.group) (s : List V)
    (L : Domain V X) (c : GeneratorCoset S.group)

theorem test_size :
    let n := m + Fintype.card I * w
    (B.test T f s c).left.generators.length ≤
      c.generators.length + (s.length + (m+n)*(n+m)) ∧
    (B.test T f s c).right.generators.length = c.generators.length := by
  let r := issue T f s c
  let t := B.lifts T f s c
  let n := m + Fintype.card I * w
  have hp : r.second.generators.length = c.generators.length := List.length_map _
  have hq : r.first.length = s.length := List.length_map _
  have hk : t.kernel.length ≤ r.first.length + (m+n)*(n+m) :=
    Lifts.kernelList_length (S.numberRows T).range.subtype Q.subtype
      (S.numberRows T).range.subtype_injective _ _
  rw [hq] at hk
  change (r.rebase (B.chart T).top t).first.length ≤ _ ∧
    (r.rebase (B.chart T).top t).second.generators.length = c.generators.length
  rw [(r.rebase_size _ t).1,(r.rebase_size _ t).2,hp]
  exact ⟨Nat.add_le_add_left hk _,rfl⟩

theorem recovery_size (a : Tables.Answer (S.numberRows T).range)
    (ha : Tables.Compact (m + Fintype.card I * w) a)
    (b : GeneratorCoset V) (hb : B.recover T f s L c a = some b) :
    let n := m + Fintype.card I * w
    let d := Fintype.card X
    b.generators.length ≤ n^2 + (s.length + (B.copies B.hidden).length + (n+d)*(d+n)) := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hb
  refine (pull_length _ _ _ L (B.chart T).view u).trans ?_
  rw [List.length_map,Fintype.card_fin]
  exact Nat.add_le_add_right ((issue T f s c).restore_length _ (B.lifts T f s c) a _ ha u hu) _

end Roster

end GI.Abelian.Types.Projection.Rows

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport GI.Tables.Size

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (a : FullAttachment R t e) (S : Core t hd k)
    (budget : Bounds t e (lateTable t) q) (h : a.gate)
    (f : R.ShortAnswers t.rules)

theorem list_sizes (c : GeneratorCoset (a.parent.problem.visible a.system).range)
    (hc : (a.projectedProgram S budget h).run f = some c) :
    let A := a.parent.problem
    let B := A.roster a.system a.base a.relations h.2 a.parent.pair
    let T := A.baseView a.system a.base
    let z := A.syncTest a.system a.base a.parent.pair a.relations h.2 a.cells h.1 c
    let v := vectorSize t j
    (B.chartGens T).length ≤ v^14 ∧ (B.chart T).invisible.length ≤ v^13 ∧
      z.left.generators.length ≤ v^15 ∧ z.right.generators.length ≤ v^14 := by
  let A := a.parent.problem
  let y := a.parent.pair
  let B := A.roster a.system a.base a.relations h.2 y
  let T := A.baseView a.system a.base
  let v := vectorSize t j
  let m := a.parent.top + Fintype.card a.labels
  let g := A.restored a.system a.base a.cells h.1 c
  have h₂ : 2 ≤ v := (by decide : 2 ≤ 16).trans a.parent.bounded.large
  have hn : a.degree ≤ v := (Nat.le_add_right _ 2).trans
    ((a.chart_bound S.models S.estimates budget.paths).trans (Nat.le_self_pow (by decide : 39 ≠ 0) _))
  have hm : m ≤ v := (Nat.le_add_right _ _).trans hn
  have hi : Fintype.card a.labels ≤ v := (Nat.le_add_left _ _).trans hm
  have hp : Fintype.card a.parent.points ^ 2 ≤ v^12 :=
    (Nat.pow_le_pow_left a.parent.bounded.degree 2).trans_eq (pow_mul _ 6 2).symm
  have hrows := mul (one hi) hp
  have hc' : c.generators.length ≤ m^2 := a.projectedProgram_short S budget h f c hc
  have hg : g.generators.length ≤ v^14 := (A.restored_short a.system a.base a.cells h.1 c).trans
    (plus h₂ (hc'.trans (Nat.pow_le_pow_left hm 2)) hrows)
  obtain ⟨hl,hr⟩ := B.test_size T (A.diagonal a.system a.base y) a.parent.frame.gens g
  have ht := a.parent.bounded.gens
  refine ⟨?_,?_,hl.trans (plus h₂ hg (plus h₂ ht (mul (plus h₂ (one hm) (one hn))
    (plus h₂ (one hn) (one hm))))),hr.le.trans hg⟩
  · rw [GI.Abelian.Types.Projection.Rows.Roster.chartGens,List.length_map]
    exact (A.syncGens_short a.system a.base y).trans (plus h₂ ht hrows)
  · change ((B.copies B.hidden).map _).length ≤ _
    rw [List.length_map]
    have hr' : B.hidden.length ≤ Fintype.card a.parent.points ^ 2 := by
      refine (A.baseHidden_length a.system a.base a.relations h.2).le.trans ?_
      simpa only [Nat.card_eq_fintype_card,pow_two] using a.short
    have hu := (A.baseRows a.system a.base y).insert_length
      (GI.Vector.Homogeneous.Relative.allRows a.labels) (fun _ => B.hidden) _ (fun _ => hr')
    rw [GI.Vector.Homogeneous.Relative.allRows_length] at hu
    exact hu.trans hrows

theorem recovery_width (large : 126 ≤ t.a) (small : total a.weights ≤ 2 * R.maxLog)
    (go : a.Callback hd k) (c : GeneratorCoset (a.parent.problem.visible a.system).range)
    (hc : (a.projectedProgram S budget h).run f = some c) (b : GeneratorCoset a.parent.frame.G) :
    let A := a.parent.problem
    let y := a.parent.pair
    let B := A.roster a.system a.base a.relations h.2 y
    let g := A.restored a.system a.base a.cells h.1 c
    let ans := (a.compare S budget large small go h c).body.run f
    B.recover (A.baseView a.system a.base) (A.diagonal a.system a.base y)
      a.parent.frame.gens a.parent.frame.domain g ans = some b →
    b.generators.length ≤ (vectorSize t j)^16 := by
  intro A y B g ans hb
  let T := A.baseView a.system a.base
  let v := vectorSize t j
  have h₂ : 2 ≤ v := (by decide : 2 ≤ 16).trans a.parent.bounded.large
  have hn : a.degree ≤ v := (Nat.le_add_right _ 2).trans
    ((a.chart_bound S.models S.estimates budget.paths).trans (Nat.le_self_pow (by decide : 39 ≠ 0) _))
  have hr := (a.list_sizes S budget h f c hc).2.1
  change ((B.copies B.hidden).map _).length ≤ v^13 at hr
  rw [List.length_map] at hr
  have hp := a.parent.bounded.degree
  have hs := a.parent.bounded.gens
  apply le_trans (B.recovery_size T (A.diagonal a.system a.base y)
    a.parent.frame.gens a.parent.frame.domain g ans
    ((a.compare S budget large small go h c).compact f) b hb)
  exact plus h₂ (Nat.pow_le_pow_left hn 2)
    (plus h₂ (plus h₂ hs hr) (mul (plus h₂ (one hn) hp) (plus h₂ hp (one hn))))

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

