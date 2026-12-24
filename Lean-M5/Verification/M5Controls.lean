import Verification.M5Contract

/-!
# Boundary cases for the complete answer and cost

These tests quantify over any correct answer. They do not assume a
particular enumeration of the generating sets.
-/

set_option autoImplicit false
namespace GI.Verification.M5
open GI.RAM
open GI.LogSquared.Recount

variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : FullReply n}

theorem rigid (h : FullCorrect G G z)
    (hr : ∀ σ : Equiv.Perm (Fin n), (∀ i j, G.Adj i j ↔ G.Adj (σ i) (σ j)) → σ = 1) :
    z.1 = some 1 ∧ Subgroup.closure {g | g ∈ z.2.1} = ⊥ ∧
      Subgroup.closure {g | g ∈ z.2.2} = ⊥ := by
  have small (l : List (Equiv.Perm (Fin n))) (hl : GeneratesAut G l) :
      Subgroup.closure {g | g ∈ l} = ⊥ :=
    bot_unique fun σ hσ => Subgroup.mem_bot.mpr (hr σ ((hl.2 σ).mp hσ))
  refine ⟨?_,small _ h.2.1,small _ h.2.2⟩
  cases he : z.1 with
  | none => exact ((witness h).1.mp he ⟨SimpleGraph.Iso.refl⟩).elim
  | some σ => exact congrArg some (hr σ ((witness h).2 σ he))

theorem singleton (G : SimpleGraph (Fin 1)) {z : FullReply 1} (h : FullCorrect G G z) :
    z.1 = some 1 ∧ Subgroup.closure {g | g ∈ z.2.1} = ⊥ ∧
      Subgroup.closure {g | g ∈ z.2.2} = ⊥ :=
  rigid h fun _ _ => Subsingleton.elim _ _

/-- A proposed group that never crosses between the two edges is too small,
even if it contains every independent permutation of the ends of each edge. -/
theorem insufficient {z : FullReply 4}
    (block : ∀ g ∈ z.2.1, ∀ i, (g i).val / 2 = i.val / 2) :
    ¬ FullCorrect matching ⊥ z := by
  intro h
  let K : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {g | ∀ i, (g i).val / 2 = i.val / 2}
      one_mem' := fun _ => rfl
      mul_mem' := fun {x y} hx hy i => (hx (y i)).trans (hy i)
      inv_mem' := fun {x} hx i => by simpa using (hx (x⁻¹ i)).symm }
  have sub : Subgroup.closure {g | g ∈ z.2.1} ≤ K :=
    (Subgroup.closure_le K).mpr fun g hg => block g hg
  have e : exchange ∈ K := sub (repeated_components h).2.1
  exact (by decide : (exchange 0).val / 2 ≠ (0 : Fin 4).val / 2) (e 0)

theorem trailing (x : FullReply n) {t : Bits} (ht : t ≠ []) :
    (Codec.fullReply n).decode ((Codec.fullReply n).put x ++ t) = none := by
  cases h : (Codec.fullReply n).decode ((Codec.fullReply n).put x ++ t) with
  | none => rfl
  | some y => exact (ht (fullReply_no_suffix x y t h).2).elim

theorem missing_list (u : Option (Equiv.Perm (Fin n))) (l : List (Equiv.Perm (Fin n))) :
    (Codec.fullReply n).decode
      ((Codec.answer n).put u ++ (Codec.permutation n).list.put l) = none := by
  cases h : (Codec.fullReply n).decode
      ((Codec.answer n).put u ++ (Codec.permutation n).list.put l) with
  | none => rfl
  | some y =>
    have extra : (Codec.fullReply n).decode
        ((Codec.fullReply n).put y ++ [false]) = some (u,l,[]) := by
      rw [← (Codec.fullReply n).decode_iff.mp h, List.append_assoc]
      exact (Codec.fullReply n).decode_put (u,l,[])
    rw [trailing y (by decide : [false] ≠ [])] at extra
    cases extra

/-- A budget consisting only of the input and output lengths cannot pay
for a single program, including skip. -/
theorem strict_charge {p : Program} {w y : Bits} {L : ℕ} (h : RunsIn p w y L) :
    w.length + y.length < L := by
  obtain ⟨c,t,run,_,cost⟩ := h
  have pos : c > 0 := by
    cases run with
    | @next _ _ _ _ c _ _ move _ =>
      have hp := step_positive p [] (State.initial w)
      rw [move] at hp
      change 0 < c at hp
      omega
  omega

theorem memory_charge :
    (replay 3 ⟨[.seq (.op (.store 0 0)) (.op (.load 0 1))],
      State.initial [true,false,true]⟩).map (fun r =>
      (r.1.ticks,r.1.reads,r.1.writes,r.1.addressBits,r.1.total,r.2.reg 1)) =
      some (3,1,1,6,11,[true]) := rfl

end GI.Verification.M5
