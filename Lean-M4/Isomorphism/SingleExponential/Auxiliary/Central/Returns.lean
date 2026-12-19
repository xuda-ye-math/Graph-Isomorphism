import GIMachine.Auxiliary.SingleExponential.Central.Returns
import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
import GIMachine.Quartic.Solvable.Selection.Cosets
import GIMachine.First.Cap.Log

/-!
# Computing the derived stabilizer and the refinement

The orbit and stabilizer use equality of numbered labels. Keep the
ambient action throughout the derived subgroup calculation, then use
membership in that subgroup to compare cosets.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open First.Affine.Chart First.Quartic.Inflation First.Quartic.LabelScheme GI.Service

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Visible Δ (fun i => q (e i)) := by
  have p {γ : Type} {Θ : Formula.Context γ} {f : γ → β} (t : Inclusion Δ Θ f) :
      Inclusion Γ Θ (e ∘ f) :=
    ⟨t.port ∘ r,fun k i => (t.value (r k) i).trans (he k _)⟩
  exact ⟨h.base.weaken ⟨r,he⟩,h.degree.pull e r he,h.budget.pull e r he,
    Word.pull h.generators e r he,h.count.pull e r he,fun t => h.read (p t),
    fun t => h.move (p t),fun t => h.change (p t),fun t => h.entry (p t)⟩

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => q z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun i => q (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem card : Num Γ (fun i => Fintype.card (q i).I) :=
  h.count.congr fun i => by rw [(q i).labels.size_eq,Nat.card_eq_fintype_card]

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem atLabel : Local Γ q i := h.read (e := id) ⟨id,fun _ _ => rfl⟩ i hi

theorem extension : Native.Visible Γ (fun a => (q a).extension (i a)) :=
  ⟨h.base,(h.atLabel i hi).size⟩

theorem act (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a))) :
    Num Γ (fun a => (q a).rank ((q a).P.ρ.act (i a) (g a))) :=
  h.move (e := id) ⟨id,fun _ _ => rfl⟩ i hi g hg

theorem matching : Seed.Matches Γ (fun a => (q a).P.ρ) i (fun a => (q a).v.act) := by
  intro β Δ e r he g k hg hk
  have p := h.pull (Δ := Δ) e r he
  have b := hi.pull (Δ := Δ) e r he
  apply (bit_eq_num (p.act _ b g hg) (p.act _ b k hk)).congr
  intro z
  rw [rank,rank,Fin.val_inj,Equiv.apply_eq_iff_eq]

theorem orbit :
    PermList Γ (fun a => ((q a).orbit (i a)).map (q a).v.act) :=
  Seed.stages (fun a => (q a).P.ρ) i (fun a => (q a).v.act) (fun a => (q a).l)
    h.degree h.card h.generators (fun _ => Sift.orbitReps_length _ _ _) (h.matching i hi)

theorem stabilizers :
    PermList Γ (fun a => ((q a).stabilizers (i a)).map (q a).v.act) :=
  Schreier.list (ρ := fun a => (q a).P.ρ) (x := i) (f := fun a => (q a).v.act)
    (h.matching i hi) h.degree (fun a => (q a).orbit (i a)) (h.orbit i hi)
    (fun a => (q a).l) h.generators

theorem fixed :
    PermList Γ (fun a => ((q a).fixedList (i a)).map ((q a).subgroup (i a)).act) := by
  apply Word.congr (h.stabilizers i hi)
  intro a
  change _ = (Codec.permutation _).list.put
    (((q a).fixedList (i a)).map ((q a).v.act ∘ ((q a).P.stab (i a)).subtype))
  rw [← List.map_map,fixedList,fullList,liftList_map]

theorem derived :
    PermList Γ (fun a => ((q a).derivedList (i a)).map (q a).v.act) := by
  have b := Locate.Subgroup.derived_word (fun a => (q a).subgroup (i a))
    (fun a => (q a).fixedList (i a)) (fun _ => 1) h.degree (h.fixed i hi) (Num.const _ 1)
  apply Word.congr b
  intro a
  let u := (q a).subgroup (i a)
  let l : List ((q a).P.stab (i a)) := NormalList.derived u.D.ρ u.D.points ((q a).fixedList (i a)) 1
  exact congrArg (Codec.permutation (q a).v.n).list.put
    (show l.map ((q a).v.act ∘ ((q a).P.stab (i a)).subtype) =
      (l.map ((q a).P.stab (i a)).subtype).map (q a).v.act from List.map_map.symm)

theorem cuts : CutData.Visible Γ (fun a => (q a).cuts (i a)) := by
  refine ⟨h.degree,h.budget,Word.congr (h.derived i hi) ?_⟩
  exact fun a => congrArg (Codec.permutation _).list.put ((q a).cutList (i a)).symm

theorem isReturn (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a))) :
    Num Γ (fun a => bit (g a ∈ (q a).P.derived (i a))) := by
  apply ((h.derived i hi).member hg h.degree).congr
  intro a
  rw [listGroup_map,Subgroup.mem_map_iff_mem (q a).v.faithful,(q a).derived]

theorem tails : PermList Γ (fun a => ((q a).packet (i a)).tails.map (q a).v.act) := by
  have hb : Num Γ (fun a => (q a).limit) := (Cap.fixed_power h.budget 2).mul h.count
  apply Solvable.Selection.tails_word (fun a => (q a).P.derived (i a)) (fun a => (q a).v.act)
    (fun a => (q a).l) (fun a => (q a).testReturn (i a)) (fun a => (q a).testReturn_iff (i a))
    h.degree hb h.generators (fun a => (q a).small (i a))
  intro β Δ e r he g k hg hk
  have a := h.pull (Δ := Δ) e r he
  have t : Scan.Table Δ (fun z => (q (e z)).v.act (g z * (k z)⁻¹)) := by
    apply Word.congr (hg.mul (hk.inv a.degree) a.degree)
    intro z
    simp only [map_mul,map_inv]
  exact (a.isReturn _ (hi.pull e r he) _ t).congr fun _ =>
    congrArg bit (propext (cosets_iff _ _ _).symm)

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
