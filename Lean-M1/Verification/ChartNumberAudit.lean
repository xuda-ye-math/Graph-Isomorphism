import GIMachine.First.Affine.Chart.Number.Action

/-!
# Audit of the small-factor action

The output uses one-based labels after the degree header. The decoding
test below uses arbitrary source and target lifts, including lifts that
differ from the representatives used by the computation.
-/

noncomputable section

namespace GI.Verification.ChartNumber

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine.Chart GI.Tables.Fixed

section Semantics

variable {H : Type} [Group H] {d s : ℕ} (u : Joint.Section d s H) (w : u.Seed)

theorem read (g : H) (hf : w.moved g = w.T) (a b : w.K) (tail : Bits) :
    lookup (w.number (Number.project w a)).val
      ((Codec.permutation w.order).put
        (w.number.permCongr (Transport.turn w g hf).toEquiv) ++ tail) =
      some ((w.number (Number.project w b)).val + 1) ↔
        g⁻¹ * a.val.val * g / b.val.val ∈ u.B := by
  rw [lookup_perm, Option.some.injEq, Nat.succ.injEq, Fin.val_inj, Equiv.permCongr_apply,
    w.number.symm_apply_apply, w.number.injective.eq_iff, ← Subtype.val_inj]
  change (Transport.turn w g hf (Number.project w a)).val = _ ↔ _
  rw [Transport.turn_val]
  change u.shift g (u.project a.val) = u.project b.val ↔ _
  rw [← u.move_project, ← Subtype.val_inj]
  change QuotientGroup.mk' u.B (MulAut.conjNormal g⁻¹ a.val).val =
    QuotientGroup.mk' u.B b.val.val ↔ _
  rw [MulAut.conjNormal_apply, inv_inv]
  exact QuotientGroup.eq_iff_div_mem

theorem traversal :
    (Seed.sectionRoots u w).map (u.project.subgroupMap w.K) =
      List.ofFn w.number.symm :=
  Number.ordered_of_elements w _ (Seed.sectionRoots_map u w)

theorem composition (g h : H) (hg : w.moved g = w.T) (hh : w.moved h = w.T)
    (hm : w.moved (g * h) = w.T) :
    w.number.permCongr (Transport.turn w (g * h) hm).toEquiv =
      w.number.permCongr (Transport.turn w h hh).toEquiv *
      w.number.permCongr (Transport.turn w g hg).toEquiv := by
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.permCongr_apply,
    Equiv.permCongr_apply, w.number.symm_apply_apply]
  apply congrArg w.number
  apply Subtype.ext
  exact Transport.shift_mul u g h (w.number.symm i).val

end Semantics

section Execution

variable {α : Type} {Γ : Context α} (z : α → Affine.Chart.Job)

theorem execution (h : Seeded Γ z) (ho : Num Γ (fun i => (z i).w.order))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))
    (hf : ∀ i, (z i).w.moved (g i) = (z i).w.T) (L : Layout Γ) :
    ∃ (P : Program) (A k : ℕ), ∀ (s : State) (i : α) (n : ℕ),
      (∀ j, s.reg (L.reg j) = Γ.val j i) →
      (∀ j, (Γ.val j i).length ≤ n) →
      (∀ j, L.base ≤ j → s.reg j = []) →
      ∃ (t : State) (steps : ℕ), Executes P s t steps ∧ steps ≤ A * (n+1)^k ∧
        t = s.set L.dst (Codec.nat.put (z i).w.order ++
          (entries ((z i).numbered (g i) (hf i)) ++ s.reg L.dst)) ∧
        (∀ a b : (z i).w.K, lookup ((z i).w.number (Number.project (z i).w a)).val (t.reg L.dst) =
          some (((z i).w.number (Number.project (z i).w b)).val + 1) ↔
            (g i)⁻¹ * a.val.val * g i / b.val.val ∈ (z i).B.group) ∧
        ∀ j, (z i).w.order ≤ j → lookup j (t.reg L.dst) = none := by
  obtain ⟨P,A,k,run⟩ := Word.compile (Number.action z h ho g hg hf)
    L.reg L.dst L.base L.below L.output L.apart
  refine ⟨P,A,k,?_⟩
  intro s i n hr hn ht
  obtain ⟨steps,hp,hs⟩ := run s i n hr hn ht
  refine ⟨_,steps,hp,hs,?_,?_,?_⟩
  · simp only [permutation_put, List.append_assoc]
  · intro a b
    rw [State.set_here]
    exact read (z i).step.context (z i).w (g i) (hf i) a b (s.reg L.dst)
  · intro j hj
    rw [State.set_here]
    exact lookup_outside _ hj _

end Execution

#print axioms Number.elements_order
#print axioms Number.ordered_of_elements
#print axioms Number.projects
#print axioms Number.hit_iff
#print axioms Number.row
#print axioms Number.test
#print axioms Number.locate
#print axioms Number.table
#print axioms Number.sectionAction
#print axioms Number.action
#print axioms read
#print axioms traversal
#print axioms composition
#print axioms execution

end GI.Verification.ChartNumber
