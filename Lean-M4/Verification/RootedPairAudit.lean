import GIMachine.Graph.Rooted.Start
import GIReduce.Graph.Controller.Explore

/-!
# Independent checks of rooted masks and the initial group

Compare each transmitted half of the mask with a breadth-first
search on the corresponding original input rows, at every radius.
Expand the initial generator specification and the machine bound.
-/

namespace GI.Verification.RootedPair

open GI.Graph GI.Graph.Rooted GI.Graph.Rooted.Pair GI.RAM GI.RAM.Formula
open GI.RAM.GraphControl.Rooted

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)

noncomputable def layers : ℕ → Bits
  | 0 => start n a.val b.val
  | k+1 => advance (view G H (layers k))

theorem layer_spec (k : ℕ) :
    (layers G H a b k).length ≤ 4*n ∧ (view G H (layers G H a b k)).Represents
      (U G H a b) (R G H a b) k (label G H a b) := by
  induction k with
  | zero => exact ⟨start_length _ _ _, start_rep G H a b⟩
  | succ k ih => exact ⟨advance_length _ _ _ _, advance_rep ih.2⟩

private theorem projected (k i : ℕ) :
    (∃ v ∈ explored (U G H a b) (R G H a b) k, label G H a b v = i) ↔
      (∃ x ∈ explored G {a} k, x.val = i) ∨ (∃ y ∈ explored H {b} k, n+y.val = i) := by
  let x : At G a := ⟨a,rfl⟩
  let y : At H b := ⟨b,rfl⟩
  have er : R G H a b = Sum.inl '' ({x} : Set (At G a)) ∪ Sum.inr '' ({y} : Set (At H b)) := by
    ext
    simp [R, roots, x, y, or_comm]
  have hl := (ClosedRange.component (At G a)).reached {x} k
  have hr := (ClosedRange.component (At H b)).reached {y} k
  rw [Set.image_singleton] at hl hr
  change explored G {a} k = _ at hl
  change explored H {b} k = _ at hr
  rw [er, U, explored_union, (ClosedRange.left _ _).reached, (ClosedRange.right _ _).reached,
    hl, hr]
  constructor
  · rintro ⟨v, ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩, he⟩
    · exact .inl ⟨z.val, ⟨z,hz,rfl⟩, he⟩
    · exact .inr ⟨z.val, ⟨z,hz,rfl⟩, he⟩
  · rintro (⟨_, ⟨z,hz,rfl⟩, he⟩ | ⟨_, ⟨z,hz,rfl⟩, he⟩)
    · exact ⟨_, .inl ⟨z,hz,rfl⟩, he⟩
    · exact ⟨_, .inr ⟨z,hz,rfl⟩, he⟩

theorem two_searches {r t : Rows n} (hr : Presents r G) (ht : Presents t H) (k : ℕ) :
    let m := layers G H a b k
    m.length ≤ 4*n ∧ ∀ i : Fin n,
      (field m i.val = 1 ↔ Search.marks r a k i = true) ∧
      (field m (n+i.val) = 1 ↔ Search.marks t b k i = true) := by
  intro m
  obtain ⟨hl,h⟩ := layer_spec G H a b k
  refine ⟨hl, fun i => ?_⟩
  have test (j : ℕ) (hj : j < n+n) :
      field m j = 1 ↔
        (∃ x ∈ explored G {a} k, x.val = j) ∨ (∃ y ∈ explored H {b} k, n+y.val = j) := by
    have e : (view G H m).old j = field m j := ite_eq_left hj
    rw [← e]
    exact (h.seen j hj).trans (projected G H a b k j)
  rw [Search.marks_iff hr, Search.marks_iff ht, test _ (by omega), test _ (by omega)]
  constructor
  · constructor
    · rintro (⟨x,hx,he⟩ | ⟨y,_,he⟩)
      · exact Fin.ext he ▸ hx
      · omega
    · exact fun hi => .inl ⟨i,hi,rfl⟩
  · constructor
    · rintro (⟨x,_,he⟩ | ⟨y,hy,he⟩)
      · omega
      · exact Fin.ext (Nat.add_left_cancel he) ▸ hy
    · exact fun hi => .inr ⟨i,hi,rfl⟩

theorem one_generator :
    let p := view G H (start n a.val b.val)
    let data := initial p a.val (n+b.val)
    data.length ≤ 32 ∧ field data 0 = 1 ∧
    ∃ g : stageGroup (U G H a b) (R G H a b) 0,
      (∀ t, t = 1 ∨ t = g) ∧
      ∀ x, let e := (start_rep G H a b).old.index
           Packet.readFirst 2 0 data 0 (e x).val = (e (g.val x)).val := by
  intro p data
  refine ⟨initial_length _ _ _, initial_count _ _ _, Seed.generator G H a b,
    Seed.alternatives G H a b, ?_⟩
  intro x e
  have hl : (p.neighbors a.val).size = color (U G H a b) (Seed.left G H a b).val :=
    (start_rep G H a b).degree (Seed.left G H a b).val
  have hr : (p.neighbors (n+b.val)).size = color (U G H a b) (Seed.right G H a b).val :=
    (start_rep G H a b).degree (Seed.right G H a b).val
  unfold data
  rw [initial_image _ _ _ _ ((e x).isLt.trans_eq (Seed.count G H a b)),
    hl, hr]
  exact (Seed.numbered G H a b e x).symm

theorem startup {deg : ℕ} (hd : 40 ≤ deg) :
    ∃ (p : Program) (C e : ℕ), ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)
      (s : State) (size : ℕ), RAM.Rooted.Ready deg size s →
      s.reg 7 = ones n → s.reg 9 = ones (a.val+1) → s.reg 3 = ones (b.val+1) →
      s.reg 34 = matrix G → s.reg 35 = matrix H →
      let m := layers G H a b 0
      let data := initial (view G H m) a.val (n+b.val)
      RunsTo p s ((((s.set 33 []).set 31 m).set 32 data).set 36
        (ones (field (s.reg 24) (a.val+1)))) (C*(size+1)^e) := by
  obtain ⟨p, _, ⟨C,e,price⟩, run⟩ := RAM.Rooted.begin_command hd
  refine ⟨p, C, e, ?_⟩
  intro n G H a b s size hs hn ha hb hg hh m data
  have h := ((run s size hs).1).mono (price size)
  simp only [RAM.Rooted.beginTrial, RAM.Rooted.frame, RAM.Rooted.viewAt,
    RAM.Rooted.order, RAM.Rooted.left, RAM.Rooted.right, RAM.Rooted.turns,
    hn, ha, hb, hg, hh, ones_length, Nat.add_sub_cancel] at h
  exact h

theorem progress {deg : ℕ} (hd : 40 ≤ deg) :
    ∃ (p : Program) (C e : ℕ), ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)
      (s : State) (size k r : ℕ), RAM.Rooted.Ready deg size s →
      s.reg 7 = ones n → s.reg 34 = matrix G → s.reg 35 = matrix H →
      s.reg 31 = layers G H a b k → s.reg 36 = ones (r+1) →
      let f := (view G H (layers G H a b k)).fresh.size
      RunsTo p s (((((s.set 33 (ones (f*f))).set 31 (layers G H a b (k+1))).set 32
        (s.reg 0)).set 36 (ones r)).set 0 []) (C*(size+1)^e) := by
  obtain ⟨p, _, ⟨C,e,price⟩, run⟩ := RAM.Rooted.advance_command hd
  refine ⟨p, C, e, ?_⟩
  intro n G H a b s size k r hs hn hg hh hm hr f
  have h := ((run s size hs).1).mono (price size)
  simp only [RAM.Rooted.advance, RAM.Rooted.frame, RAM.Rooted.current, RAM.Rooted.order,
    hn, hg, hh, hm, hr, ones_length, Nat.add_sub_cancel] at h
  exact h

#print axioms startup
#print axioms progress
#print axioms two_searches
#print axioms one_generator
#print axioms GI.Graph.Rooted.Pair.start_rep
#print axioms GI.Graph.Rooted.Pair.advance_eq
#print axioms GI.Graph.Rooted.Pair.view_color
#print axioms GI.Graph.Rooted.Pair.initial_valid
#print axioms GI.Graph.Rooted.Pair.initial_word
#print axioms GI.Graph.Rooted.Pair.advance_word

end GI.Verification.RootedPair
