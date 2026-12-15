import Isomorphism.First.Quartic.Radical.Program

/-!
# Checks for the quartic radical and listed header

Read only the degree and the two table packets. The sequential run
restores every register except zero, including any saved registers
before the free bank. The second cost uses the length increase from
the first execution.
-/

namespace GI.Verification.QuarticRadicalAudit

open GI.RAM GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Quartic
open GI.RAM.First.Quartic (radical_word prepared_word)

variable {d p : ℕ} (r : Rates)

theorem description {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    (x : ∀ i, ImageTask (d i) 10) (hd : ∀ i, 5 ≤ d i)
    (ha : First.Affine.Data Γ x) (hp : Formula.Num Γ (fun i => 2 ^ (d i ^ 2))) :
    Formula.Word Γ (fun i => First.Affine.profile (Fixed.Quartic.prepare r (x i)).z.toState) ∧
    Formula.Word Γ (fun i => First.Quartic.description (Fixed.Quartic.prepare r (x i))) :=
  ⟨radical_word r hd x ha hp,prepared_word r x hd ha hp⟩

theorem header_machine (deg : ℕ) {G : Type} [Group G] {R : Faithful.Numbered d p G}
    {t : Tables.Input G} (x : Tables.Residual R t 10) (hd : 5 ≤ d) (s : State)
    (hs : (localPort (deg + 13)).prepared d s)
    (ht : s.reg (30 + deg) = (t.packet R).encode) (hw : s.reg 0 = adjustOutput x) :
    let n := 2 ^ (d ^ 2) + (t.packet R).encode.length + d + (adjustOutput x).length + 2
    let m := First.Quartic.Launch.coefficient deg r * n ^ First.Quartic.Launch.exponent deg r
    let E := First.Quartic.Labels.build r
    RunsTo (.seq (First.Quartic.Launch.program deg r) (E.code (deg + 13))) s
      (s.set 0 (header r hd x)) (1 + m + E.A * ((adjustOutput x).length + m + 1)^E.b) := by
  intro n m E
  have hr := prepare_run hd x deg r s hs ht hw
  have hi := Driver.register_length hr 0
  rw [hw,State.set_here] at hi
  have hh : First.high (deg + 13) (s.set 0 (prepared x r)) := by
    intro i h
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (.inr h)
  have he := header_run r hd x (deg + 13) _ hh (State.set_here ..)
  rw [State.set_set] at he
  exact hr.seq (he.mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hi 1) _)))

theorem labels (d : ℕ) (x : ImageTask d 10) (hd : 5 ≤ d) :
    let z := (Fixed.Quartic.prepare r x).z
    let M := Fixed.Quartic.Labels.marks hd z
    M.active = Finset.univ ∧ M.m ≤ 13 * Nat.clog 2 x.b + 1 ∧
      M.n ≤ 13 * Nat.clog 2 x.b * 2 ^ (d ^ 2) + 1 := by
  intro z M
  have hc := Fixed.Quartic.Canonical.prepared r x
  unfold M
  rw [Fixed.Quartic.Canonical.marks_eq hd z hc]
  exact ⟨Fixed.Quartic.Canonical.active _,Fixed.Quartic.Canonical.dimensions _ hc⟩

#print axioms GI.RAM.First.Quartic.Chart.images
#print axioms GI.RAM.First.Quartic.centralizer
#print axioms GI.RAM.First.Quartic.Walk.transition
#print axioms GI.RAM.First.Quartic.walk_word
#print axioms GI.RAM.First.Quartic.radical_word
#print axioms GI.RAM.First.Quartic.prepared_word
#print axioms GI.RAM.First.Quartic.Launch.run
#print axioms GI.RAM.First.Quartic.Profile.markings
#print axioms GI.RAM.First.Quartic.copies_table
#print axioms GI.RAM.First.Quartic.Labels.header
#print axioms GI.Graph.FirstPlans.Frame.Layers.Quartic.header_word
#print axioms GI.Graph.FirstPlans.Frame.Layers.Quartic.prepare_run
#print axioms GI.Graph.FirstPlans.Frame.Layers.Quartic.header_length
#print axioms GI.Graph.FirstPlans.Frame.Layers.Quartic.job_header
#print axioms description
#print axioms header_machine
#print axioms labels

end GI.Verification.QuarticRadicalAudit
