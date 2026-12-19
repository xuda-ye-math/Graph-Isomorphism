import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.SidesRAM

/-!
# The second factor inside a center stabilizer

The same construction as for the first factor, on the other two parts. Their
letters are the complement of the letters of the first part.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Forest.Display

open Recursion

variable {q : Instance} {x : Frame history q} (d : Display x (Fin 3))

/-- The letters of the other two parts are the complement of those of the first. -/
theorem domain_rest : d.domain Parts.firstᶜ = (d.domain Parts.first)ᶜ := by
  have hu : d.domain Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [d.domain_size, Parts.width, d.parts.sum]
  ext a
  rw [Finset.mem_compl]
  have ha : a ∈ d.domain Finset.univ := hu ▸ Finset.mem_univ a
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
  constructor
  · intro h m
    obtain ⟨j, hj, hja⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, hka⟩ := Finset.mem_biUnion.mp m
    have hjk : j ≠ k := fun e => (Finset.mem_compl.mp hj) (e ▸ hk)
    exact Finset.disjoint_left.mp (d.D.separate j k hjk) hja hka
  · intro h
    refine Finset.mem_biUnion.mpr ⟨i, ?_, hi⟩
    rw [Finset.mem_compl]
    intro hf
    exact h (Finset.mem_biUnion.mpr ⟨i, hf, hi⟩)

end GI.Auxiliary.SingleExponential.Forest.Display

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

section

variable {w : Site} (a : Part w) {r : Hand} (B : a.q.DemandAt r)

/-- Generators of the second factor inside the center stabilizer. -/
def restSide (three : Display w.x (Fin 3)) : List w.x.K :=
  (Centers.commutators three (Tree.centerStab B) (a.centerGens B) Parts.firstᶜ).map
    (Tree.centerStab B).subtype

theorem restSide_le (three : Display w.x (Fin 3)) :
    listGroup (a.restSide B three) ≤ Tree.centerStab B := by
  rw [restSide, listGroup_map]
  exact Subgroup.map_subtype_le _

/-- The list of the second factor. -/
def restAt (d : Displayed w.x) : List w.x.K :=
  match d with
  | .trivial _ => []
  | .product _ _ _ _ three _ _ => a.restSide B three

theorem restAt_le (d : Displayed w.x) : listGroup (a.restAt B d) ≤ Tree.centerStab B := by
  cases d with
  | trivial _ =>
    change Subgroup.closure {g : w.x.K | g ∈ ([] : List w.x.K)} ≤ _
    rw [Subgroup.closure_le]
    intro g hg
    exact absurd hg List.not_mem_nil
  | product _ _ _ _ three _ _ => exact a.restSide_le B three

end

/-- The second factor as a choice of lists. -/
def restSides : SideList where
  list d a _ B := a.restAt B d
  le d a _ B := a.restAt_le B d

theorem restSides_renders : restSides.Renders := by
  intro c α Γ w d f a r B v u
  let P := fun i => DomainWire.hasParts (d i)
  apply cases_word (P := P) (DomainWire.tag d v.masks)
  · let e := @Subtype.val α P
    choose b hb using fun j : Subtype P =>
      Partition.of_parts (w := w (e j)) (d (e j)) j.property
    have m : Word (Γ.reindex e) (fun j => DomainWire.packet (b j).d (b j).three) :=
      (v.masks.reindex e).congr fun j => by rw [Function.comp_apply,hb]; rfl
    have three := (DomainWire.read (d := fun j => (b j).d) (e := fun j => (b j).three) m).2
    have dom₁ : AnchorRAM.Domain (Γ.reindex e) (fun j => (b j).three)
        (fun _ => Parts.first) :=
      (three.get (fun _ => 0) (Num.const _ 0)).congr fun j => by
        simp [Display.domain, Parts.first]
    have dom : AnchorRAM.Domain (Γ.reindex e) (fun j => (b j).three)
        (fun _ => Parts.firstᶜ) :=
      (AnchorRAM.Moving.outside (v.frame.degree.reindex e) dom₁).congr fun j =>
        congrArg _ ((b j).three.domain_rest).symm
    have hl : PermList (Γ.reindex e) (fun j => ((a (e j)).centerGens (B (e j))).map
        (AnchorRAM.Moving.labels (Tree.centerStab (B (e j))))) := by
      apply Word.congr (Synchronization.Tree.rootCenterGensWord (u.reindex e))
      intro j
      apply congrArg (Codec.permutation _).list.put
      have e1 : ((a (e j)).centerGens (B (e j))).map (Tree.centerStab (B (e j))).subtype =
          Tree.rootCenterGens (B (e j)) (a (e j)).q.gens (a (e j)).q.top :=
        Covering.inside_map _ _ _
      exact (congrArg (List.map (a (e j)).q.u) e1).symm.trans
        (List.map_map (g := (a (e j)).q.u) (f := (Tree.centerStab (B (e j))).subtype)
          (l := (a (e j)).centerGens (B (e j))))
    have cm := AnchorRAM.Moving.commutators (fun j => (a (e j)).centerGens (B (e j)))
      (v.frame.degree.reindex e) hl dom
    apply Word.congr cm
    intro j
    apply congrArg (Codec.permutation _).list.put
    change _ = ((a (e j)).restAt (B (e j)) (d (e j))).map _
    rw [hb j]
    exact (List.map_map (g := (a (e j)).q.u) (f := (Tree.centerStab (B (e j))).subtype)
      (l := Centers.commutators (b j).three (Tree.centerStab (B (e j)))
        ((a (e j)).centerGens (B (e j))) Parts.firstᶜ)).symm
  · let e := @Subtype.val α (fun i => ¬ P i)
    choose t ht using fun j : {i // ¬ P i} =>
      Partition.no_parts (w := w (e j)) (d (e j)) j.property
    apply Word.congr (PermList.empty (Γ := Γ.reindex e) (fun j => Fintype.card (w (e j)).j.X))
    intro j
    apply congrArg (Codec.permutation _).list.put
    change _ = ((a (e j)).restAt (B (e j)) (d (e j))).map _
    rw [ht j]
    rfl

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
