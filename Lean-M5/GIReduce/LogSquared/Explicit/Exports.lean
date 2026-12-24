import GIReduce.LogSquared.Explicit.Strings

/-!
# Existence of full replies and tests for information lost under projection
-/

namespace GI.LogSquared.Explicit

variable {v : ℕ} {c : Cover (Fin v)}

theorem Request.ternary (q : Request c) : TernaryClosed q.solutions := by
  cases q with
  | intersection a b =>
    intro g h k hg hh hk
    exact ⟨rightSet_ternary _ _ hg.1 hh.1 hk.1, rightSet_ternary _ _ hg.2 hh.2 hk.2⟩
  | table n ρ cell law => exact matches_ternary law
  | strings n ρ a b =>
    rw [show (Request.strings (c := c) n ρ a b).solutions = Matches ρ (stringTable ρ a b)
      from (Set.ext (stringTable_iff ρ a b)).symm]
    exact matches_ternary (stringTable_compatible ρ a b)

/-- Existence only. Listing an entire subgroup is not a costed algorithm. -/
theorem Request.representable (q : Request c) : ∃ r, Complete c q.solutions r := by
  classical
  let S := c.project ⁻¹' q.solutions
  have ht : TernaryClosed S := by
    intro g h k hg hh hk
    change c.project (g * h⁻¹ * k) ∈ q.solutions
    rw [map_mul,map_mul,map_inv]
    exact q.ternary hg hh hk
  rcases Set.eq_empty_or_nonempty S with he|⟨x,hx⟩
  · exact ⟨none,he.symm,fun _ h => by contradiction⟩
  obtain ⟨K,hK⟩ := ternary_is_rightSet ht hx
  let s := (Set.toFinite (K : Set c.group)).toFinset.toList
  have hs : listGroup s = K := by
    have he : {g | g ∈ s} = (K : Set c.group) := by ext; simp [s]
    rw [listGroup,he,Subgroup.closure_eq]
  refine ⟨some ⟨compressGenerators s,x⟩,?_,?_⟩
  · change RightSet (listGroup (compressGenerators s)) x = S
    rw [listGroup_compressGenerators,hs,hK]
  intro z hz
  cases Option.some.inj hz
  have h := compressGenerators_length c.group.subtype c.group.subtype_injective s
  exact (show (compressGenerators s).length ≤ v^2 by
    simpa [Nat.pow_two] using h).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-- Every cell is observable even when the whole row action is trivial. -/
theorem singleton_table (ρ : RightAction c.denote (Fin 1)) (a : GeneratorCoset c.group) :
    ∃ law, (Request.table (c := c) 1 ρ (fun _ _ => some a) law).solutions =
      projected c (some a) := by
  have law : Compatible ρ (fun _ _ => projected c (some a)) :=
    ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ _ _ hg hh hk => rightSet_ternary _ _ hg hh hk⟩
  exact ⟨law,Set.ext fun _ => ⟨fun h => h 0,fun h _ => h⟩⟩

theorem missing_denominator {S : Set c.denote} {a : GeneratorCoset c.group}
    (h : ¬ c.denominator ≤ listGroup a.generators) : ¬ Complete c S (some a) :=
  fun hc => h hc.success.2.2.1

theorem missing_kernel {n : ℕ} (ρ : RightAction c.denote (Fin n)) (a b : Fin n → Bits)
    {z : GeneratorCoset c.group} (h : ¬ (ρ.comap c.project).toPerm.ker ≤ listGroup z.generators) :
    ¬ Complete c (Request.strings (c := c) n ρ a b).solutions (some z) :=
  fun hc => h (strings_complete ρ a b z hc).2.2.1

end GI.LogSquared.Explicit

