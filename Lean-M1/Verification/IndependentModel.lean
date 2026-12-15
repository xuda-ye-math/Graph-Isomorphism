import GIModel
import GIMachine.Copy
import GIReduce.Query.Bounds

/-!
# Independent audit of Stage 0

The evaluator statement below reads a concrete bit layout, runs the fuelled
interpreter and inspects the final register directly. The degree bound no
longer appears among the universally quantified parameters. The proof uses
monotonicity to recover the public specification for every upper bound.
-/

namespace GI.IndependentModel

private def field (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def labels {n : ℕ} (l : List (Fin n)) : List Bool :=
  field l.length ++ l.flatMap fun i => field (i.val + 1)

private def rows {n : ℕ} (r : Fin n → List (Fin n)) : List Bool :=
  field n ++ (List.ofFn r).flatMap labels

private def wire {n : ℕ} (r s : Fin n → List (Fin n)) : List Bool :=
  field n ++ (rows r ++ rows s)

private def measured {n : ℕ} (r s : Fin n → List (Fin n)) : ℕ :=
  max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)

private def bound (C a b n d : ℕ) : ℕ :=
  C * 2 ^ (a * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ b

private theorem bound_mono (C a b n : ℕ) {d e : ℕ} (h : d ≤ e) :
    bound C a b n d ≤ bound C a b n e := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left a h)
    (Nat.add_le_add_left (Nat.log_mono_right (Nat.add_le_add_left
      (Nat.log_mono_right (Nat.add_le_add_right h 4)) 1)) 1)

variable {n : ℕ} {r r' s s' : Fin n → List (Fin n)}

private theorem wire_eq (r s : Fin n → List (Fin n)) : wire r s = encodeInput r s := by
  change field n ++ (rows r ++ rows s) =
    field n ++ ((field (List.ofFn r).length ++ (List.ofFn r).flatMap labels) ++
      (field (List.ofFn s).length ++ (List.ofFn s).flatMap labels))
  rw [List.length_ofFn, List.length_ofFn]
  rfl

private theorem positive_eq (σ : Equiv.Perm (Fin n)) :
    true :: labels (List.ofFn σ) = (Codec.answer n).put (some σ) := rfl

/-- The public claim is equivalent to executing one program, with sufficient
fuel for the measured graph pair, and seeing either the single zero bit
or the explicit image list of an isomorphism. -/
theorem evaluator_iff :
    UniformGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let limit := bound C a b n (measured r s)
        ∃ c final, RAM.run limit ⟨[p], RAM.State.initial w⟩ = some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ¬ Nonempty (G ≃g H)) ∨
            ∃ e : G ≃g H, final.reg 1 = true :: labels (List.ofFn e)) := by
  rw [uniform_iff_rows]
  constructor
  · rintro ⟨p, C, a, b, hc, h⟩
    refine ⟨p, C, a, b, hc, ?_⟩
    intro n G H r s hr hs
    have hdeg := (actualDegree_le_iff (G := G) (H := H) (r := r) (s := s) hr hs
      (actualDegree r s)).mp le_rfl
    obtain ⟨ans, hcorrect, c, final, halt, hout, cost⟩ :=
      h n _ G H r s hdeg.1 hdeg.2 hr hs
    dsimp only
    rw [wire_eq]
    refine ⟨c, final, halt.run_eq _ ?_, ?_, ?_⟩
    · exact le_trans ((Nat.le_add_left c _).trans (Nat.le_add_right _ _)) cost
    · rwa [hout]
    · cases ans with
      | none => exact Or.inl ⟨hout, hcorrect⟩
      | some σ => exact Or.inr ⟨isoOfCorrect hcorrect, hout⟩
  · rintro ⟨p, C, a, b, hc, h⟩
    refine ⟨p, C, a, b, hc, ?_⟩
    intro n d G H r s hG hH hr hs
    obtain ⟨c, final, run, cost, out⟩ := h n G H r s hr hs
    rw [wire_eq] at run cost
    have hdeg := (actualDegree_le_iff hr hs d).mpr ⟨hG, hH⟩
    have hcost := cost.trans (bound_mono C a b n hdeg)
    have halt := RAM.halts_of_run _ run
    rcases out with ⟨he, hne⟩ | ⟨e, he⟩
    · rw [he] at hcost
      exact ⟨none, hne, c, final, halt, he, hcost⟩
    · have hwire : final.reg 1 = (Codec.answer n).put (some e.toEquiv) := he.trans (positive_eq _)
      exact ⟨some e.toEquiv, correct_of_iso e, c, final, halt, hwire, hwire ▸ hcost⟩

private theorem rows_length (hr : ∀ i, (r i).Perm (r' i)) :
    (rows r).length = (rows r').length := by
  simp only [rows, List.length_append, List.length_flatMap, List.map_ofFn]
  have he : (fun xs => (labels xs).length) ∘ r = (fun xs => (labels xs).length) ∘ r' := by
    funext i
    simp only [Function.comp_apply, labels, List.length_append, (hr i).length_eq,
      ((hr i).flatMap_right (fun j => field (j.val + 1))).length_eq]
  rw [he]

/-- Reordering changes neither the charged input length nor the internal
degree. It can change the actual word and hence the program's execution. -/
theorem reorder (hr : ∀ i, (r i).Perm (r' i)) (hs : ∀ i, (s i).Perm (s' i)) :
    (encodeInput r s).length = (encodeInput r' s').length ∧
      internalDegree r s = internalDegree r' s' := by
  constructor
  · rw [← wire_eq, ← wire_eq]
    simp only [wire, List.length_append, rows_length hr, rows_length hs]
  · have h₁ : (fun i => (r i).length) = fun i => (r' i).length := funext fun i => (hr i).length_eq
    have h₂ : (fun i => (s i).length) = fun i => (s' i).length := funext fun i => (hs i).length_eq
    simp only [internalDegree, actualDegree, Rows.degree, h₁, h₂]

/-- Store and reload one bit at the address initially supplied in register
zero. Both operations have to pay for that whole address. -/
private def roundTrip : RAM.Program :=
  .seq (.op (.push 2 true)) (.seq (.op (.store 0 2)) (.op (.load 0 1)))

theorem memory_iff (w out : List Bool) (limit : ℕ) :
    RAM.RunsIn roundTrip w out limit ↔ out = [true] ∧ 3 * w.length + 8 ≤ limit := by
  let s := RAM.State.initial w
  have he := (RAM.Executes.op s (.push 2 true)).seq
    ((RAM.Executes.op _ (.store 0 2)).seq (RAM.Executes.op _ (.load 0 1)))
  have halt := he.halts
  simp only [s, RAM.Op.cost, RAM.Op.apply, RAM.State.set, RAM.State.initial, ↓reduceIte,
    Nat.reduceEqDiff, List.headD_cons] at halt
  constructor
  · rintro ⟨c, t, h, rfl, hc⟩
    obtain ⟨rfl, rfl⟩ := h.unique halt
    simp at hc ⊢
    omega
  · rintro ⟨rfl, hc⟩
    refine ⟨_, _, halt, ?_, ?_⟩
    · simp
    · simp
      omega

/-- The full I/O fee is forced by deterministic execution, also when the
word is empty. -/
theorem copy_iff (w out : List Bool) (limit : ℕ) :
    RAM.RunsIn (RAM.copy 0 1 2) w out limit ↔ out = w ∧ 15 * w.length + 3 ≤ limit := by
  constructor
  · rintro ⟨c, t, h, rfl, hc⟩
    have he := RAM.copy_exec (RAM.State.initial w) (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) rfl
    obtain ⟨rfl, rfl⟩ := h.unique he.halts
    simp [RAM.State.initial] at hc ⊢
    omega
  · rintro ⟨rfl, hc⟩
    exact (RAM.copy_input _).mono hc

/-- The same question is asked twice. A change of representation is a
legal event for a trace even when a fixed function cannot reproduce it. -/
private def twice : Query (fun _ : Unit => Bool) Bool :=
  .charge 3 (.ask () fun first => .ask () fun second =>
    .charge (if first == second then 2 else 7) (.done (first != second)))

private def bitReplies : Query.Contract (fun _ : Unit => Bool) :=
  ⟨fun _ => True, fun _ _ => True, fun _ => 1, fun _ _ => 1, fun _ => 1⟩

theorem repeated_fee (service : Unit → Bool) (fee : ℕ) :
    twice.run service = false ∧ twice.requests service = [(), ()] ∧
      twice.totalCost service (fun _ => fee) = 5 + 2 * fee := by
  simp [twice, Query.run, Query.requests, Query.totalCost, Query.localCost]
  omega

theorem changing_reply :
    Query.ValidTrace bitReplies twice true [⟨(), false⟩, ⟨(), true⟩] 10 := by
  unfold twice
  refine .charge (c := 7) 3 ?_
  refine .ask (spec := bitReplies) (q := ()) (a := false) ⟨True.intro, True.intro, le_rfl⟩ ?_
  refine .ask (spec := bitReplies) (q := ()) (a := true) ⟨True.intro, True.intro, le_rfl⟩ ?_
  exact .charge (c := 0) 7 (.done _)

/-- The right-action convention is visible on a noncommuting pair. -/
example :
    let ρ := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin 3)))
    let a := Equiv.swap (0 : Fin 3) 1
    let b := Equiv.swap (1 : Fin 3) 2
    ρ.act 0 (a * b) = 2 ∧ ρ.act 0 (b * a) = 1 ∧
      ((Codec.answer 3).decode ((Codec.answer 3).put (some (ρ.actEquiv (a * b))))).bind
        (fun answer => answer.map (fun σ => σ 0)) = some 2 := by
  simp only [Codec.decode_put]
  decide

#print axioms evaluator_iff
#print axioms reorder
#print axioms memory_iff
#print axioms copy_iff
#print axioms repeated_fee
#print axioms changing_reply
#print axioms GI.Query.Within.substitute
#print axioms GI.Query.validTrace_bind_iff

end GI.IndependentModel
