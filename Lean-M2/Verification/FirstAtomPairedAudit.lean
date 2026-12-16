import GIMachine.First.Atom.General.Paired

/-!
# Running the two-domain lift from a literal paired list

The input is a source degree, a target permutation and the counted
list of paired generators. The projections can have unrelated degrees
and one projected column can contain repeated entries.
-/

noncomputable section

namespace GI.Verification.FirstAtomPairedAudit

open GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.Formula

structure Test where
  v : View
  w : View
  f : v.G →* w.G
  s : List v.G
  y : w.G

namespace Test

variable (t : Test)

def pairs := t.s.map fun x => (t.v.act x,t.w.act (t.f x))

def columns := (Tables.Packet.columnCodec t.v.n t.w.n).list.put t.pairs

def body := (Codec.permutation t.w.n).put (t.w.act t.y) ++ t.columns

def input := Codec.nat.put t.v.n ++ t.body

def value := t.v.D.lift t.w.D t.f t.s t.y

def output := (Codec.permutation t.v.n).put (t.v.act t.value)

theorem correct (hg : listGroup t.s = ⊤) (hf : Function.Surjective t.f) :
    t.f t.value = t.y := t.v.D.lift_eq t.w.D t.f t.s hg hf t.y

theorem degree : field t.body 0 = t.w.n := by
  rw [body,permutation_put,List.append_assoc,field_zero]

theorem rows : afterFields t.body (t.w.n+1) = t.columns :=
  Restrict.after_perm _ _ 0

end Test

theorem formula {α : Type} {Γ : Context α} (t : α → Test)
    (h : Word Γ (fun a => (t a).input)) : Word Γ (fun a => (t a).output) := by
  have hn : Num Γ (fun a => (t a).v.n) := h.headField.congr (fun _ => field_zero _ _)
  have hb : Word Γ (fun a => (t a).body) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hm := hb.headField.congr (fun a => (t a).degree)
  have hc : Scan.Batch Γ (fun a => (t a).pairs) :=
    (hb.afterFields (hm.add (Num.const _ 1))).congr (fun a => (t a).rows)
  have hy : Scan.Table Γ (fun a => (t a).w.act (t a).y) :=
    (Restrict.before_word hb hc).congr (fun _ => Restrict.before_append _ _)
  have he := hc.entries hn hm
  have hs : Image.PermList Γ (fun a => (t a).s.map (t a).v.act) := by
    apply Word.congr (Probe.mapTables (l := fun a => (t a).pairs)
      (fun _ p => p.1) hc.count he.left)
    intro a
    simp only [Test.pairs,List.map_map,Function.comp_def]
  have ht : Image.PermList Γ (fun a => (t a).s.map ((t a).w.act.comp (t a).f)) := by
    apply Word.congr (Probe.mapTables (l := fun a => (t a).pairs)
      (fun _ p => p.2) hc.count he.right)
    intro a
    simp only [Test.pairs,List.map_map,Function.comp_def]
    rfl
  exact General.Paired.lift (fun a => (t a).v) (fun a => (t a).w) (fun a => (t a).f)
    (fun a => (t a).s) (fun a => (t a).y) hn hm hs ht hy

def trace (w : Bits × Bits) := ∃ t : Test, w.1 = t.input ∧ w.2 = t.output

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (t : Test) (s : State), high k s →
      ∃ c, Halts ⟨[P k],s.set 0 t.input⟩ c
        (s.set 0 ((Codec.permutation t.v.n).put (t.v.act (t.v.D.lift t.w.D t.f t.s t.y)))) ∧
        c ≤ A * (t.input.length+1)^b := by
  let v := fun w : Subtype trace => Classical.choose w.property
  let src := fun w : Subtype trace => w.val.1
  let dst := fun w : Subtype trace => w.val.2
  have hw : Word (Restrict.single src) (fun w => (v w).input) :=
    (Restrict.input src).congr (fun w => (Classical.choose_spec w.property).1)
  have result : Word (Restrict.single src) dst :=
    (formula v hw).congr (fun w => (Classical.choose_spec w.property).2.symm)
  obtain ⟨P,A,b,run⟩ := Restrict.single_program result
  refine ⟨P,A,b,?_⟩
  intro k t s high
  let w : Subtype trace := ⟨(t.input,t.output),t,rfl,rfl⟩
  obtain ⟨c,hc,le⟩ := run k w s high
  exact ⟨c,hc.halts,le⟩

#print axioms Test.correct
#print axioms General.Paired.lift
#print axioms formula
#print axioms program

end GI.Verification.FirstAtomPairedAudit
