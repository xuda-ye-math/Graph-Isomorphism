import Isomorphism.First.Alternative.Labels.Key
import Isomorphism.First.Alternative.Promotion.Wire

/-!
# Independent checks for the owner search

The key is tested field by field. The external execution statement
starts with one unmodified faithful payload. Its program and polynomial
are chosen before the degree, action and input are quantified.
-/

noncomputable section

namespace GI.Verification.OwnerLabelsAudit

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable GI.Faithful

structure Case where
  d : ℕ
  x : Faithful.Input d
  hd : 5 ≤ d
  hs : 1 < x.degree

def ports : Context Case := ⟨Unit,fun _ z => z.x.payload.encode⟩

theorem raw :
    Word ports (fun z =>
      let t := terminal z.hd z.x z.hs
      Codec.nat.put t.m ++ (Codec.nat.put z.x.degree ++
        (List.ofFn fun i => (t.cell i).val).flatMap Codec.nat.put)) :=
  Promotion.labels (x := Case.x) Case.hd Case.hs (Word.input ports ())

theorem external :
    ∃ (p : Program) (A k : ℕ), ∀ {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
      let t := terminal hd x hs
      RunsIn p x.payload.encode
        (Codec.nat.put t.m ++ (Codec.nat.put x.degree ++
          (List.ofFn fun i => (t.cell i).val).flatMap Codec.nat.put))
        (A*(x.payload.encode.length+1)^k) := by
  obtain ⟨p,A,k,hr⟩ := raw.compile (fun _ => 0) 1 2 (by intros; decide) (by decide)
    (by intros; decide)
  refine ⟨p,A+2,k+5,?_⟩
  intro d hd x hs
  let n := x.payload.encode.length
  let t := terminal hd x hs
  have run := hr (State.initial x.payload.encode) ⟨d,x,hd,hs⟩ n (fun _ => rfl)
    (fun _ => le_rfl) (by intro j hj; simp [State.initial,show j ≠ 0 by omega])
  change RunsTo p _ ((State.initial x.payload.encode).set 1 (Promotion.key t.cell ++ []))
    (A*(n+1)^k) at run
  rw [List.append_nil] at run
  change RunsIn p _ (Promotion.key t.cell) _
  apply run.application (State.set_here ..)
  have hn : x.degree+1 ≤ n := by
    unfold n
    rw [Payload.encode,List.length_append,Codec.nat_length]
    exact Nat.le_add_right _ _
  have hu : n ≤ (n+1)^(k+5) :=
    (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _)
  have hv : (Promotion.key t.cell).length ≤ (n+1)^(k+5) :=
    (Promotion.key_length t).trans ((Nat.pow_le_pow_left
      (show x.degree+2 ≤ n+1 by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hw := Nat.mul_le_mul_left A (Nat.pow_le_pow_right
    (show 0 < n+1 by omega) (show k ≤ k+5 by omega))
  rw [Nat.add_mul]
  change n + _ + _ ≤ A * (n+1)^(k+5) + 2 * (n+1)^(k+5)
  omega

theorem exact_cells {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree) :
    let t := terminal hd x hs
    let w := Promotion.key t.cell
    field w 0 = t.m ∧ field w 1 = x.degree ∧
    (∀ i : Fin x.degree, field w (i.val+2) = (t.cell i).val) ∧
    ∀ i j : Fin x.degree, field w (i.val+2) = field w (j.val+2) ↔
      (x.domain.forest x.cover.generators x.cover.generated (Nat.clog 2 x.degree)).r i j := by
  let P := x.domain.terminal x.cover.generators x.cover.generated
  let t := terminal hd x hs
  refine ⟨(Kernel.key_rows t.cell).1,(Kernel.key_rows t.cell).2,Kernel.key_at t.cell,?_⟩
  intro i j
  change First.Parent.lookup _ _ = First.Parent.lookup _ _ ↔ _
  rw [Kernel.key_at,Kernel.key_at,Fin.val_inj]
  refine (P.cell_eq i j).trans ?_
  unfold P Service.Domain.terminal
  rw [Fintype.card_fin]

#print axioms Labels.table_length
#print axioms Labels.foldFin
#print axioms Labels.Source.positive
#print axioms Labels.Source.negative
#print axioms Labels.pass_grid
#print axioms Labels.close_grid
#print axioms Labels.orbit_eq
#print axioms Labels.initial_grid
#print axioms Labels.admissible_check
#print axioms Labels.join_grid
#print axioms Labels.next_grid
#print axioms Labels.terminal_grid
#print axioms Labels.ranks
#print axioms Labels.numbered_word
#print axioms Labels.numbered_eq
#print axioms Promotion.labels
#print axioms raw
#print axioms external
#print axioms exact_cells

end GI.Verification.OwnerLabelsAudit
