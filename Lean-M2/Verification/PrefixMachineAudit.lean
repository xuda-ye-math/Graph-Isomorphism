import GIMachine.First.Prefix.Plain

/-!
# Independent checks for the prefix stabilizer bit program

The evaluator test specifies the literal input, filtered Sims entries
and output. It permits arbitrary private registers and memory. The two
boundary tests identify the generated subgroups at both ends of the
prefix interval.
-/

namespace GI.Verification.PrefixMachineAudit

open GI.RAM GI.RAM.First

set_option exponentiation.threshold 720 in
theorem evaluator (k : ℕ) :
    ∃ (code : Program) (C : ℕ), ∀ (N m : ℕ), m ≤ N →
      ∀ (gs : List (Equiv.Perm (Fin N))) (s : State),
      (∀ i, i ≤ 29 → s.reg i = []) → (∀ i, 30+k ≤ i → s.reg i = []) →
      ∃ (ys : List (Equiv.Perm (Fin N))) (cost : ℕ), ys.length ≤ N^2 ∧
        cost ≤ C*(16+N+gs.length)^720 ∧
        ys.map GraphIso.PermData.ofPerm = GraphIso.Sims.entriesFrom m
          (GraphIso.Sims.build N (List.range N).toArray (gs.map GraphIso.PermData.ofPerm)).2.1 ∧
        (∀ p : Equiv.Perm (Fin N), p ∈ Subgroup.closure {g | g ∈ ys} ↔
          p ∈ Subgroup.closure {g | g ∈ gs} ∧ ∀ i : Fin N, i.val < m → p i = i) ∧
        ∀ fuel, cost ≤ fuel → GI.RAM.run fuel
          ⟨[code],s.set 0 (Codec.nat.put m ++
            (Codec.nat.put N ++ (Codec.permutation N).list.put gs))⟩ =
          some (cost,s.set 0 ((Codec.permutation N).list.put ys)) := by
  refine ⟨Prefix.program k,Prefix.A k,?_⟩
  intro N m hm gs s hl hh
  obtain ⟨cost,hr,hb⟩ := Prefix.run k m hm gs s hl hh
  exact ⟨FrameTable.Kernel.prefix m gs,cost,
    by rw [pow_two]; exact FrameTable.Kernel.prefix_length m gs,
    hb,FrameTable.Kernel.rows_prefix m gs,FrameTable.Kernel.prefix_group m gs hm,
    hr.halts.run_eq⟩

theorem boundary {N : ℕ} (gs : List (Equiv.Perm (Fin N))) :
    listGroup (FrameTable.Kernel.prefix 0 gs) = listGroup gs ∧
    listGroup (FrameTable.Kernel.prefix N gs) = ⊥ := by
  constructor
  · ext p
    rw [FrameTable.Kernel.prefix_group 0 gs (Nat.zero_le _) p]
    simp
  ext p
  rw [FrameTable.Kernel.prefix_group N gs le_rfl p,Subgroup.mem_bot]
  constructor
  · intro h
    exact Equiv.ext fun i => h.2 i i.isLt
  rintro rfl
  exact ⟨Subgroup.one_mem _,fun _ _ => rfl⟩

set_option exponentiation.threshold 720 in
theorem empty (m : ℕ) {N : ℕ} (hm : m ≤ N) (k : ℕ) (s : State)
    (hl : low s) (hh : high k s) :
    ∃ ys : List (Equiv.Perm (Fin N)), listGroup ys = ⊥ ∧
      RunsTo (Prefix.program k) (s.set 0 (Codec.nat.put m ++ (Codec.nat.put N ++ [false])))
        (s.set 0 ((Codec.permutation N).list.put ys)) (Prefix.A k * (16+N)^720) := by
  refine ⟨FrameTable.Kernel.prefix m [],?_,Prefix.run k m hm [] s hl hh⟩
  have he : listGroup ([] : List (Equiv.Perm (Fin N))) = ⊥ := by simp [listGroup]
  exact le_bot_iff.mp fun p hp =>
    he ▸ ((FrameTable.Kernel.prefix_group m [] hm p).mp hp).1

#print axioms GraphIso.Sims.RunsWithin.tableEntriesProg
#print axioms GraphIso.Sims.wf_tableEntriesProg
#print axioms FrameTable.Kernel.rows_prefix
#print axioms FrameTable.Kernel.prefix_group
#print axioms FrameTable.Kernel.prefix_length
#print axioms Prefix.entry_wf
#print axioms Prefix.entry_run
#print axioms Prefix.price
#print axioms Prefix.trace
#print axioms Prefix.block_run
#print axioms Prefix.prepare_run
#print axioms Prefix.decode_run
#print axioms Prefix.run
#print axioms evaluator
#print axioms boundary
#print axioms empty

end GI.Verification.PrefixMachineAudit
