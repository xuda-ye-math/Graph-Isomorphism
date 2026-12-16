import GIMachine.First.Affine.Chart.Orbit.Result
import GIMachine.First.Affine.Chart.Seed.Transport
import GIMachine.First.Restrict.Single

/-!
# Execution check for ordered factor representatives and one lookup

Only a degree, a seed permutation, a query permutation, the ambient
generators and the two endpoint lists are supplied. The program
must return the entire ordered list followed by the unique position
of the queried conjugate. The proof ranges over arbitrary sections,
with no supply of coordinates or factor counts.
-/

namespace GI.Verification.FirstChartOrbitAudit

open GI.RAM GI.RAM.First GI.RAM.Formula GI.Tables.Fixed
open GI.Faithful (Perm)

structure Trial where
  G : Type
  [group : Group G]
  d : ℕ
  n : ℕ
  u : Joint.Section d n G
  w : u.Seed
  g : G
  j : w.Index
  hit : w.moved (w.pos j) = w.moved g

attribute [instance] Trial.group

namespace Trial

variable (t : Trial)

def input :=
  let c := Codec.permutation t.n
  Codec.nat.put t.n ++ (c.put (t.u.upperBase.action t.w.g) ++
    (c.put (t.u.base.action t.g) ++ (c.list.put (t.u.base.gens.map t.u.base.action) ++
      (c.list.put (t.u.factor.lower.map t.u.base.action) ++
        c.list.put (t.u.factor.upper.map t.u.base.action)))))

def output :=
  (Codec.permutation t.n).list.put (t.w.reps.map t.u.base.action) ++ Codec.nat.put t.j.val

theorem unique (k : t.w.Index) : t.w.moved (t.w.pos k) = t.w.moved t.g ↔ k = t.j :=
  ⟨fun h => t.w.unique (h.trans t.hit.symm), fun h => h.symm ▸ t.hit⟩

end Trial

variable {α : Type} {Γ : Context α} {n : α → ℕ} {tail : α → Bits}

theorem readTable (g : ∀ i, Perm (n i)) (hn : Num Γ n)
    (hw : Word Γ (fun i => (Codec.permutation (n i)).put (g i) ++ tail i)) :
    Scan.Table Γ g ∧ Word Γ tail := by
  have ht : Word Γ tail := (hw.afterFields (hn.add (Num.const _ 1))).congr
    (fun i => Restrict.after_perm (g i) (tail i) 0)
  exact ⟨(Restrict.before_word hw ht).congr (fun _ => Restrict.before_append _ _),ht⟩

theorem readList (l : ∀ i, List (Perm (n i))) (hn : Num Γ n)
    (hw : Word Γ (fun i => (Codec.permutation (n i)).list.put (l i) ++ tail i)) :
    Image.PermList Γ l ∧ Word Γ tail := by
  have ht : Word Γ tail := by
    apply (hw.afterFields (((hn.add (Num.const _ 1)).mul hw.headField).add
      (Num.const _ 1))).congr
    intro i
    let w := (l i).flatMap (Codec.permutation (n i)).put
    change afterFields ((Codec.nat.put (l i).length ++ w) ++ tail i)
      (((n i + 1) * field ((Codec.nat.put (l i).length ++ w) ++ tail i) 0) + 1) = _
    rw [List.append_assoc,field_zero,Restrict.after_succ]
    exact Restrict.after_perms (l i) (tail i) 0
  exact ⟨(Restrict.before_word hw ht).congr (fun _ => Restrict.before_append _ _),ht⟩

theorem formula (t : α → Trial) (h : Word Γ (fun i => (t i).input)) :
    Word Γ (fun i => (t i).output) := by
  let n := fun i => (t i).n
  let u := fun i => (t i).u
  let w := fun i => (t i).w
  let c := fun i => Codec.permutation (n i)
  let ambient := fun i => (u i).base.gens.map (u i).base.action
  let low := fun i => (u i).factor.lower.map (u i).base.action
  let up := fun i => (u i).factor.upper.map (u i).base.action
  let ends := fun i => (c i).list.put (low i) ++ (c i).list.put (up i)
  let lists := fun i => (c i).list.put (ambient i) ++ ends i
  let query := fun i => (u i).base.action (t i).g
  let marker := fun i => (u i).upperBase.action (w i).g
  have hn : Num Γ n := h.headField.congr (fun _ => field_zero _ _)
  have packet : Word Γ (fun i => (c i).put (marker i) ++ ((c i).put (query i) ++ lists i)) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  obtain ⟨hm,hq⟩ := readTable (tail := fun i => (c i).put (query i) ++ lists i) marker hn packet
  obtain ⟨hg,hl⟩ := readTable (tail := lists) query hn hq
  obtain ⟨ha,he⟩ := readList (tail := ends) ambient hn hl
  obtain ⟨hb,hu⟩ := readList (tail := fun i => (c i).list.put (up i)) low hn he
  have hr := Affine.Chart.Seed.generators u w hn hb hu hm
  have reps := Affine.Chart.Orbit.sectionReps u w hn hm hr ha
  have index := Affine.Chart.Orbit.sectionIndex u w hn hm hr reps
    (fun i => (t i).g) hg (fun i => (t i).j) (fun i => (t i).hit)
  exact Word.append reps index.put

def graph (p : Bits × Bits) := ∃ t : Trial, p.1 = t.input ∧ p.2 = t.output

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (t : Trial) (s : State), high k s →
      ∃ c, Halts ⟨[P k],s.set 0 t.input⟩ c (s.set 0
        ((Codec.permutation t.n).list.put (t.w.reps.map t.u.base.action) ++
          Codec.nat.put t.j.val)) ∧ c ≤ A * (t.input.length + 1)^b := by
  let t := fun p : Subtype graph => Classical.choose p.property
  let src := fun p : Subtype graph => p.val.1
  let dst := fun p : Subtype graph => p.val.2
  have pack : Word (Restrict.single src) (fun p => (t p).input) :=
    (Restrict.input src).congr (fun p => (Classical.choose_spec p.property).1)
  have result : Word (Restrict.single src) dst :=
    (formula t pack).congr (fun p => (Classical.choose_spec p.property).2.symm)
  obtain ⟨P,A,b,run⟩ := Restrict.single_program result
  refine ⟨P,A,b,?_⟩
  intro k u s h
  obtain ⟨c,hc,le⟩ := run k ⟨(u.input,u.output),u,rfl,rfl⟩ s h
  exact ⟨c,hc.halts,le⟩

theorem fromSection :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) {G : Type} [Group G] {d n : ℕ}
      (u : Joint.Section d n G) (w : u.Seed) (g : G) (s : State), high k s →
      let C := Codec.permutation n
      let input := Codec.nat.put n ++ (C.put (u.upperBase.action w.g) ++
        (C.put (u.base.action g) ++ (C.list.put (u.base.gens.map u.base.action) ++
          (C.list.put (u.factor.lower.map u.base.action) ++
            C.list.put (u.factor.upper.map u.base.action)))))
      ∃ (j : w.Index) (c : ℕ), (∀ i, w.moved (w.pos i) = w.moved g ↔ i = j) ∧
        Halts ⟨[P k],s.set 0 input⟩ c
          (s.set 0 (C.list.put (w.reps.map u.base.action) ++ Codec.nat.put j.val)) ∧
        c ≤ A * (input.length + 1)^b := by
  obtain ⟨P,A,b,run⟩ := program
  refine ⟨P,A,b,?_⟩
  intro k G _ d n u w g s h
  obtain ⟨r,hr,he⟩ := w.covers.2 g
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  let t : Trial := { G := G, d := d, n := n, u := u, w := w, g := g, j := j, hit := he }
  obtain ⟨c,hc,le⟩ := run k t s h
  exact ⟨j,c,t.unique,hc,le⟩

#print axioms fromSection
#print axioms Trial.unique
#print axioms program
#print axioms formula
#print axioms readTable
#print axioms readList
#print axioms Affine.Chart.Orbit.compare_iff
#print axioms Affine.Chart.Orbit.point_iff
#print axioms Affine.Chart.Orbit.test
#print axioms Affine.Chart.Orbit.sectionIndex
#print axioms Affine.Chart.Orbit.sectionReps
#print axioms Affine.Chart.Seed.generators
#print axioms Affine.Chart.Seed.givenRoot
#print axioms Affine.Chart.Orbit.reps
#print axioms Affine.Chart.Orbit.index

end GI.Verification.FirstChartOrbitAudit
