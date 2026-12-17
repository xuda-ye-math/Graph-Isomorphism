import Isomorphism.Quartic.Graph.Segments.Dispatch

/-!
# The queue invariant

Replies are appended in order, including the failures. The remaining
encoded jobs and the accumulated replies never exceed their original
bounds. The fee of a recursive child enters the sum with coefficient
one, independently of the number of its siblings.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k N : ℕ} {r : Rates} {j : Case r} {C : Control.Code} {s : State}
    {I : Block} {finish : Program} (hs : j.Ready deg s)
    (hn : C.next = codeNext deg I finish)

include hs hn in
theorem advance (a : Task (Request j)) (hv : Valid deg k I j C N a)
    (hi : (item a.item).length ≤ N) (x : Bits) (hx : x.length ≤ 4*N+2) :
    Control.Moves deg C (j.port k) (s.set 0 (Control.middle (item a.item ++ x)))
      (s.set 0 (Control.middle (x ++ a.reply))) a.log (a.fee + stepCost N) := by
  cases h : a.item with
  | none =>
    rw [Valid,h] at hv
    obtain ⟨e,f⟩ := hv
    rw [e,f]
    have h₁ := hs.1.1 1 (.inl (by decide))
    have m := LocalRun.basic (P := j.port k) (missing_run s h₁ x)
    have b := Control.split_run (p := beginJob deg I) (q := .basic missing) false x m
    have c := Control.split_run (p := Control.split (beginJob deg I) (.basic missing))
      (q := .basic finish) true (false :: x) b
    unfold codeNext at hn
    rw [← hn] at c
    apply Segment.mono (Control.middle_run (deg := deg) (c := C) _ c)
    unfold stepCost
    omega
  | some uv =>
    obtain ⟨u,v⟩ := uv
    rw [Valid,h] at hv
    obtain ⟨z,qs,rs,p,q,e,hcost,_,imp,child⟩ := hv
    rw [h,item,List.length_cons,List.length_cons,List.length_append,
      Driver.frame_length,Driver.frame_length] at hi
    rw [e]
    exact Segment.mono (dispatch hs hn (by omega : u.length ≤ N)
      (by omega : v.length ≤ N) hx imp child) (Nat.add_le_add_right hcost _)

theorem state_cons (x : Bits) (a : Item) (l : List Item) (y : Bits) :
    state x (a :: l) y = item a ++ state x l y := by
  rw [state,List.flatMap_cons,List.append_assoc,state]

theorem state_append (x : Bits) (l : List Item) (y z : Bits) :
    state x l y ++ z = state x l (y ++ z) := by
  simp only [state,List.append_assoc,List.cons_append]

include hs hn in
theorem queue (l : List (Task (Request j))) (hv : ∀ a ∈ l, Valid deg k I j C N a)
    {x : Bits} (hx : x.length ≤ N) (hi : (l.flatMap (item ∘ Task.item)).length ≤ N)
    (y : Bits) (hy : y.length + (l.flatMap Task.reply).length ≤ N) :
    Control.Moves deg C (j.port k)
      (s.set 0 (Control.middle (state x (l.map Task.item) y)))
      (s.set 0 (Control.middle (state x [] (y ++ l.flatMap Task.reply))))
      (l.flatMap Task.log) ((l.map Task.fee).sum + l.length * stepCost N) := by
  induction l generalizing y with
  | nil =>
    simp only [List.map_nil,List.flatMap_nil,List.append_nil,List.sum_nil,List.length_nil,
      Nat.zero_mul,Nat.zero_add]
    exact Segment.nil
  | cons a l ih =>
    rw [List.forall_mem_cons] at hv
    rw [List.flatMap_cons,List.length_append,Function.comp_apply] at hi
    rw [List.flatMap_cons,List.length_append] at hy
    have ht : (state x (l.map Task.item) y).length ≤ 4*N+2 := by
      rw [state,List.length_append,List.flatMap_map,List.length_cons,List.length_append,
        Driver.frame_length]
      change (l.flatMap (item ∘ Task.item)).length + (2*x.length+1+y.length+1) ≤ _
      omega
    have head : Control.Moves deg C (j.port k) _ _ _ _ := advance hs hn a hv.1 (by omega) _ ht
    rw [state_append] at head
    have rest : Control.Moves deg C (j.port k) _ _ _ _ := ih hv.2 (by omega) (y ++ a.reply) (by rw [List.length_append]; omega)
    have all : Control.Moves deg C (j.port k) _ _ _ _ := Segment.append head rest
    rw [List.append_assoc y] at all
    rw [List.map_cons,state_cons,List.flatMap_cons,List.flatMap_cons,List.map_cons,
      List.sum_cons,List.length_cons,Nat.succ_mul]
    apply Segment.mono all
    omega

end GI.Quartic.Table.Lower.Segments
