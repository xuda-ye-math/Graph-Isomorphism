import GITheory.Table.SingleExponential.Examples
import GIReduce.Table.SingleExponential.Projected

/-!
# Checks on large alternating sections and correlated tables

One quotient has two invisible coordinates and the other has one.
Each section is tested on its own faithful presentation. The two-row
test accepts the full preimage of the diagonal. Translating only its
second row by a non-diagonal element forces an empty answer.
-/

noncomputable section

namespace GI.SingleExponential.Table.Examples

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition
open GI.Vector.Homogeneous.Terminal

variable {d : ℕ}

theorem letters_branch {H : Type} [Group H] {s a : ℕ}
    (r : Rates) (hd : 5 ≤ d) (h : GI.Simple.ExceptionalOrder.{0} d a)
    (x : Joint.Section d s H) (large : requestScale d ^ GI.Simple.sparseExponent a 0 < x.seed.order) :
    ∃ z, ((Joint.OrderLocator.locate r hd h).locate x).1 = .letters z := by
  simp only [Joint.OrderLocator.locate,Joint.Section.Seed.identifyOrder,dite_eq_right large.not_ge]
  exact ⟨_,rfl⟩

theorem large_section (r : Rates) (hd : 9 ≤ d) (a : ℕ) (ha : 2 ^ (128*a+5) ≤ d) :
    let y := exampleSection hd
    let u := (Work.search r d).find y
    requestScale d ^ a < y.order ∧
    (∃ g, g ≠ 1 ∧ g ∈ listGroup y.low) ∧
    9 ≤ (y.sample u.1).points.length ∧ (y.sample u.1).points.length ≤ d ∧
    u.2 ≤ (supplement r (Work.extra r)).localPrice.work.eval (requestScale d)
      (16 + (d+d+2)) := by
  intro y u
  obtain ⟨g,hg,_,hk,_⟩ := hidden d
  have h := (y.sample u.1).size
  exact ⟨large hd ha,⟨g,hg,by rw [y.kernel]; exact hk⟩,h.1,h.2,
    Work.priced r y _ (by omega) (by omega)⟩

theorem testClass (d : ℕ) : GammaHat d (Twin d) := by
  have h : GammaHat d (A d) :=
    (GammaHat.perm (show Fintype.card (Fin d) ≤ d by simp)).subgroup _
  exact Wreath.product_class h h

def base (hd : 5 ≤ d) : Numbered d (d+d+2) (GroupAt d) where
  action := action d
  injective := faithful d
  gens := gens ⊤
  generated := generated _
  classBound := Wreath.product_class (testClass d) (GammaHat.perm (by simp; omega))

def still (d : ℕ) : RightAction (GroupAt d) (Fin 2) :=
  ⟨fun i _ => i,fun _ => rfl,fun _ _ _ => rfl⟩

def row (u : GroupAt d) (i : Fin 2) := if i = 0 then 1 else u

def cell (u : GroupAt d) (i j : Fin 2) : Answer (GroupAt d) :=
  if i = j then some ⟨gens (coupled d),row u i⟩ else none

theorem entry (u g : GroupAt d) (i j : Fin 2) :
    g ∈ entries (cell u) i j ↔ i = j ∧ g ∈ RightSet (coupled d) (row u i) := by
  by_cases he : i = j
  · rw [entries,cell,ite_eq_left he,and_iff_right he]
    change g ∈ RightSet (listGroup (gens (coupled d))) _ ↔ _
    rw [generated]
  rw [entries,cell,ite_eq_right he]
  exact iff_of_false id (fun h => he h.1)

def test (u : GroupAt d) : Tables.Input (GroupAt d) where
  rows := 2
  action := still d
  cell := cell u
  compatible := by
    constructor
    · intro i j g h
      exact ((entry _ _ _ _).mp h).1
    intro i j k l g h z hg hh hz
    obtain ⟨rfl,hg₀⟩ := (entry _ _ _ _).mp hg
    obtain ⟨rfl,hh₀⟩ := (entry _ _ _ _).mp hh
    obtain ⟨rfl,hz₀⟩ := (entry _ _ _ _).mp hz
    exact (entry _ _ _ _).mpr ⟨rfl,rightSet_ternary _ _ hg₀ hh₀ hz₀⟩

theorem shown (u : GroupAt d) : Visible (visible d) (test u) := by
  constructor
  · intro g _
    exact ((still d).ker_iff_fixed g).mpr (fun _ => rfl)
  intro i j b hb
  change cell u i j = _ at hb
  unfold cell at hb
  split at hb
  · obtain rfl := Option.some.inj hb
    rw [generated]
    exact (visible d).ker_le_comap _
  contradiction

theorem solution (u : GroupAt d) (g : GroupAt d) :
    g ∈ (test u).solutions ↔ g ∈ coupled d ∧ g ∈ RightSet (coupled d) u := by
  change (∀ i : Fin 2, g ∈ entries (cell u) i i) ↔ _
  simp only [entry,true_and]
  constructor
  · intro h
    exact ⟨by simpa [row,mem_rightSet] using h 0,by simpa [row] using h 1⟩
  rintro ⟨h₀,h₁⟩ i
  fin_cases i
  · simpa [row,mem_rightSet] using h₀
  simpa [row] using h₁

theorem diagonal_exact (d : ℕ) : (test (1 : GroupAt d)).solutions =
    {g : GroupAt d | g.1.1 = g.1.2} := by
  ext g
  rw [solution,mem_rightSet,inv_one,mul_one,and_self]
  rfl

theorem disjoint (g : A d) (h : g ≠ 1) :
    (test ((g,1),1)).solutions = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hc,hr⟩ := (solution _ _).mp hu
  have hh := (coupled d).inv_mem ((coupled d).mul_mem ((coupled d).inv_mem hc)
    (mem_rightSet.mp hr))
  rw [inv_mul_cancel_left,inv_inv] at hh
  exact h hh

/-- A response witness for the test. This is not part of the deployed solver. -/
theorem response_exists {G L : Type} [Group G] [Group L] {s : ℕ}
    (R : Numbered d s G) (μ : G →* L) (w : Tables.Question d G) :
    ∃ z : w.Reply, Projected s μ w z := by
  let N := w.problem.group (addAuxiliary R w.extra)
  let P := projection μ w
  let a := w.problem.left.project P
  let b := w.problem.right.project P
  let S := P ⁻¹' (a.solutions ∩ b.solutions)
  have hs : TernaryClosed S := by
    intro g h k hg hh hk
    change P (g * h⁻¹ * k) ∈ a.solutions ∩ b.solutions
    rw [map_mul,map_mul,map_inv]
    exact ⟨rightSet_ternary _ _ hg.1 hh.1 hk.1,rightSet_ternary _ _ hg.2 hh.2 hk.2⟩
  obtain ⟨z,hz⟩ := (ternary_iff_cosetAnswer S).mp hs
  match z with
  | none => exact ⟨none,hz,fun _ h => by contradiction⟩
  | some (K,u) =>
    let D : Service.Domain w.problem.Source (Fin (w.problem.q + w.problem.q*(s+w.extra.degree))) :=
      ⟨RightAction.ofPerm N.action,by rw [RightAction.toPerm_ofPerm]; exact N.injective,
        List.finRange _,List.mem_finRange,List.nodup_finRange _⟩
    obtain ⟨l,hl,hsize⟩ := present D K
    refine ⟨some ⟨l,u⟩,?_,?_⟩
    · change RightSet (listGroup l) u = S
      rw [hl]
      exact hz
    intro v he
    obtain rfl := Option.some.inj he
    exact hsize

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d)

def matchTest (u : GroupAt d) :=
  Row.Enumeration.provider main 0 hd (base hd) (visible d) (test u) hd le_rfl
    (testClass d) (shown u) (le_refl _)

/-- Every reached answer may use any valid list of generators and representative. -/
theorem all_replies (u : GroupAt d) (f : ∀ q : Call d (Row.Enumeration.publicRates 0)
    ((test u).measure (base hd)) (GroupAt d) d, q.val.Reply)
    (hf : ∀ q ∈ (matchTest main hd u).body.requests f,
      Projected (d+d+2) (visible d) q.val (f q)) :
    let a := (matchTest main hd u).body.run f
    ((GeneratorCoset.interpret a).solutions =
      {g : GroupAt d | g.1.1 = g.1.2 ∧ g ∈ RightSet (coupled d) u}) ∧
    (u ∉ coupled d → a = none) ∧
    (u ∈ coupled d → (visible d).ker ≤
      listGroup (Tables.generators a)) := by
  intro a
  have ha : (GeneratorCoset.interpret a).solutions = (test u).solutions :=
    ((matchTest main hd u).valid f hf).1
  refine ⟨ha.trans (Set.ext (solution u)),?_,?_⟩
  · intro hu
    cases ea : a with
    | none => rfl
    | some t =>
      rw [ea] at ha
      have hrep : t.rep ∈ (test u).solutions := ha ▸
        (show t.rep ∈ (GeneratorCoset.interpret (some t)).solutions from mem_rightSet_self _ _)
      obtain ⟨hc,ht⟩ := (solution u _).mp hrep
      have h := (coupled d).inv_mem ((coupled d).mul_mem ((coupled d).inv_mem hc)
        (mem_rightSet.mp ht))
      rw [inv_mul_cancel_left,inv_inv] at h
      exact False.elim (hu h)
  intro hu
  have he : (test u).solutions = RightSet (coupled d) u := by
    apply Set.ext
    intro g
    rw [solution,mem_rightSet]
    exact and_iff_right_of_imp (fun h =>
      by simpa using (coupled d).mul_mem h hu)
  have hc := ha.trans he
  cases ea : a with
  | none =>
    rw [ea] at hc
    have ht : u ∈ (GeneratorCoset.interpret (none : Answer (GroupAt d))).solutions :=
      hc.symm ▸ mem_rightSet_self _ _
    exact False.elim ht
  | some t =>
    rw [ea] at hc
    have eq := ((rightSet_eq_iff (listGroup t.generators) (coupled d) t.rep u).mp hc).1
    change (visible d).ker ≤ listGroup t.generators
    rw [eq]
    exact (visible d).ker_le_comap _

def checked (u : GroupAt d) := (matchTest main hd u).body.run
  (fun q => Classical.choose (response_exists (base hd) (visible d) q.val))

theorem good (u : GroupAt d) : (test u).Good (d+d+2) (checked main hd u) :=
  (matchTest main hd u).valid _ fun q _ =>
    Classical.choose_spec (response_exists (base hd) (visible d) q.val)

theorem correlated :
    (GeneratorCoset.interpret (checked main hd 1)).solutions =
      {g : GroupAt d | g.1.1 = g.1.2} :=
  (good main hd _).1.trans (diagonal_exact d)

theorem empty (g : A d) (h : g ≠ 1) :
    checked main hd ((g,1),1) = none := by
  have e := (good main hd ((g,1),1)).1.trans (disjoint g h)
  cases hq : checked main hd ((g,1),1) with
  | none => rfl
  | some t =>
    rw [hq] at e
    exact False.elim (show t.rep ∈ (∅ : Set (GroupAt d)) from e ▸
      (show t.rep ∈ (GeneratorCoset.interpret (some t)).solutions from mem_rightSet_self _ _))

/-- Each fixed cutoff is exceeded by an actual member of the same family. -/
theorem beyond (a : ℕ) :
    ∃ (d : ℕ) (hd : 5 ≤ d) (g : A d),
      requestScale d ^ a < Nat.card (A d) ∧
      (∃ z : GroupAt d, z ≠ 1 ∧ z ∈ (visible d).ker ∧
        z ∈ (GeneratorCoset.interpret (checked main hd 1)).solutions) ∧
      (GeneratorCoset.interpret (checked main hd 1)).solutions =
        {u : GroupAt d | u.1.1 = u.1.2} ∧
      checked main hd ((g,1),1) = none := by
  let d := 2 ^ (128*a+5) + 9
  have hn : 9 ≤ d := Nat.le_add_left _ _
  have hd : 5 ≤ d := by omega
  have hs := large hn (Nat.le_add_right (2 ^ (128*a+5)) 9)
  have hn' : 1 < Nat.card (A d) :=
    (Nat.one_le_pow _ _ (request_pos d)).trans_lt hs
  have := (Finite.one_lt_card_iff_nontrivial (α := A d)).mp hn'
  obtain ⟨g,hg⟩ := exists_ne (1 : A d)
  obtain ⟨z,hz,hv,_,hc⟩ := hidden d
  refine ⟨d,hd,g,hs,⟨z,hz,hv,?_⟩,correlated main hd,empty main hd g hg⟩
  rw [correlated]
  exact hc

end GI.SingleExponential.Table.Examples
