import GIMachine.First.Affine.Refine.Program

/-!
# Independent checks for ordered refinement below the radical

Check that an intermediate order starts the second chief interval and
the final upper order emits nothing. Compile a machine with only four
input registers, retaining the previous destination as a suffix. Also
check that the resulting series is the one used by the affine service.
-/

namespace GI.Verification.FirstAffineRefineAudit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.First.Affine.Refine GI.Tables GI.Tables.Fixed

section Boundaries

variable {d k : ℕ} {x : ImageTask d k} {B M U : Node x}

theorem two_intervals (low : ChiefStep B.group M.group) (high : ChiefStep M.group U.group) :
    let T : Prefix B U := .join (.one low) (.one high)
    leaf T (Nat.card B.group) = [visible M] ∧
    leaf T (Nat.card M.group) = [visible U] ∧
    leaf T (Nat.card U.group) = [] := by
  have a := Subgroup.card_lt_of_lt low.strict
  have b := Subgroup.card_lt_of_lt high.strict
  simp [leaf,emit,a,b.ne',b.not_gt]

theorem one_interval (D : Splitter d k) (h : ChiefStep B.group U.group) :
    series (D.refineBelow x B U h.strict).1 = Codec.nat.put 1 ++ node U := by
  rw [Splitter.refineBelow]
  cases D.ask x B U h.strict with
  | mk v cost =>
    cases v with
    | chief _ =>
      change Codec.nat.put 1 ++ (node U ++ []) = _
      rw [List.append_nil]
    | split M lo hi =>
      exact False.elim ((h.gap M.group M.normal lo.le hi.le).elim lo.ne' hi.ne)

end Boundaries

variable {α : Type} {d : α → ℕ} (x : ∀ i, ImageTask (d i) 10) (r t : α → Rates)
    (U : ∀ i, Node (x i)) (lt : ∀ i, (Node.bot (x i)).group < (U i).group)
    (small : ∀ i, Nat.card (U i).group ≤ (x i).b ^ 14)

def inputs : Context α where
  Key := Fin 4
  val j i :=
    if j = 0 then ones (x i).b
    else if j = 1 then ones (SplitWork.threshold (x i))
    else if j = 2 then (Codec.permutation (x i).b).list.put ((x i).gens.map (x i).P.subtype)
    else (Codec.permutation (x i).b).list.put ((U i).gens.map (x i).P.subtype)

include small in
theorem machine :
    ∃ (p : Program) (A b : ℕ), ∀ (s : State) (i : α) (n : ℕ),
      s.reg 0 = ones (x i).b →
      s.reg 1 = ones (SplitWork.threshold (x i)) →
      s.reg 2 = (Codec.permutation (x i).b).list.put ((x i).gens.map (x i).P.subtype) →
      s.reg 3 = (Codec.permutation (x i).b).list.put ((U i).gens.map (x i).P.subtype) →
      (∀ j, j < 4 → (s.reg j).length ≤ n) →
      (∀ j, 5 ≤ j → s.reg j = []) →
      let D := (AtomSearch.search (r i) (d i) 10).splitter (t i)
      let T := (D.refineBelow (x i) (Node.bot (x i)) (U i) (lt i)).1
      RunsTo p s (s.set 4 ((Codec.permutation (x i).b).list.list.put (chain T) ++ s.reg 4))
        (A*(n+1)^b) := by
  let Γ := inputs x U
  have h : Image.Data Γ x :=
    ⟨Word.input Γ (0 : Fin 4),Word.input Γ (1 : Fin 4),Word.input Γ (2 : Fin 4)⟩
  have hu : Image.Given Γ x U := Word.input Γ (3 : Fin 4)
  have out := ordered x r t U lt small h hu
  obtain ⟨p,A,b,run⟩ := out.compile (fun j => j.val) 4 5
    (fun j => Nat.lt_succ_of_lt j.isLt) (by decide) (fun j => j.isLt.ne)
  refine ⟨p,A,b,?_⟩
  intro s i n h₀ h₁ h₂ h₃ bound free
  have read (j : Fin 4) : s.reg j.val = Γ.val j i := by
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  exact run s i n read (fun j => by rw [← read j]; exact bound _ j.isLt) free

theorem prepared {a : ℕ} {Γ : Context α} (hd : ∀ i, 5 ≤ d i)
    (aut : ∀ i, Simple.ExceptionalAut.{0} (d i) a)
    (F : ∀ i, GI.Tables.Fixed.First (x i)) (hf : ∀ i, IsMulCommutative (F i).U)
    (h : Image.Data Γ x) (hu : Image.Given Γ x (fun i =>
      (Radical.Cost.run (t i) (hd i) (aut i).order (x i)).1.base)) :
    Word Γ (fun i => series (Prefix.prepare (AtomSearch.search (r i) (d i) 10) (t i)
      (hd i) (aut i) (x i) (F i) (hf i)).tree) := by
  let z := fun i => (Radical.Cost.run (t i) (hd i) (aut i).order (x i)).1
  exact ordered x r t (fun i => (z i).base)
    (fun i => Prefix.strict_bot (z i) (F i) (hf i))
    (fun i => (z i).toState.small (F i) (hf i)) h hu

#print axioms leaf_order
#print axioms leaves
#print axioms Span.terminal
#print axioms split_node
#print axioms order_num
#print axioms Span.answer
#print axioms missed
#print axioms found
#print axioms step_word
#print axioms leaf_word
#print axioms series_word
#print axioms path_word
#print axioms run_series
#print axioms chain_length
#print axioms chain_bound
#print axioms chain_last
#print axioms chain_snoc
#print axioms chain_mem
#print axioms series_size
#print axioms candidates_word
#print axioms search_step
#print axioms below
#print axioms ordered
#print axioms two_intervals
#print axioms one_interval
#print axioms machine
#print axioms prepared

end GI.Verification.FirstAffineRefineAudit
