import GIMachine.Auxiliary.SingleExponential.Central.Select
import GIMachine.Auxiliary.SingleExponential.Central.Coupled
import GIMachine.Auxiliary.SingleExponential.Central.Cube
import GIMachine.Quartic.Binary.Basic

/-!
# Orbit partition of a prescribed family

Choose the first displayed label in each orbit. The tags are the
binary ranks of the chosen labels, with zero padding to a common
width. No choice of a group element enters the partition.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (i j : q.I)

def joined := ∃ g, q.P.ρ.act i g = j

theorem joined_iff : q.joined i j ↔
    ∃ k : Fin (q.orbit i).length, q.P.ρ.act i ((q.orbit i).get k) = j := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete q.P.ρ i q.l
      (show g ∈ listGroup q.l by rw [q.top]; exact Subgroup.mem_top g)
    obtain ⟨k,hk⟩ := List.get_of_mem hr
    exact ⟨k,(congrArg (q.P.ρ.act i) hk).trans he⟩
  rintro ⟨k,hk⟩
  exact ⟨_,hk⟩

theorem least : ∃ j, q.joined i j ∧ ∀ k, q.joined i k → q.rank j ≤ q.rank k := by
  classical
  have h : ∃ n, ∃ j, q.joined i j ∧ q.rank j = n :=
    ⟨q.rank i,i,⟨1,q.P.ρ.act_one i⟩,rfl⟩
  obtain ⟨j,hj,he⟩ := Nat.find_spec h
  exact ⟨j,hj,fun k hk => he.le.trans (Nat.find_min' h ⟨k,hk,rfl⟩)⟩

def root := (q.least i).choose

theorem reaches : q.joined i (q.root i) := (q.least i).choose_spec.1

theorem minimal : q.joined i j → q.rank (q.root i) ≤ q.rank j :=
  (q.least i).choose_spec.2 j

theorem root_act (g : q.v.G) : q.root (q.P.ρ.act i g) = q.root i := by
  obtain ⟨v,hv⟩ := q.reaches i
  obtain ⟨u,hu⟩ := q.reaches (q.P.ρ.act i g)
  apply q.labels.number.injective
  apply Fin.ext
  apply Nat.le_antisymm
  · apply q.minimal
    exact ⟨g⁻¹ * v,by rw [← q.P.ρ.act_mul,mul_inv_cancel_left,hv]⟩
  exact q.minimal _ _ ⟨g * u,by rw [q.P.ρ.act_mul,hu]⟩

abbrev Orbit := {x : q.I // q.root x = x}

def owner : q.Orbit := ⟨q.root i,by
  obtain ⟨g,hg⟩ := q.reaches i
  exact (congrArg q.root hg).symm.trans (q.root_act i g)⟩

abbrev partition : q.P.Partition q.Orbit where
  index := q.owner
  fixed x g := Subtype.ext (q.root_act x g)
  seed k := k.val
  entry k := Subtype.ext k.property
  reach x := by
    obtain ⟨g,hg⟩ := q.reaches x
    exact ⟨g⁻¹,(q.P.ρ.act_eq_iff _ _ _).mp hg⟩

abbrev orbits : Axes q.Orbit := q.labels.select (fun x => q.root x = x)

variable (k : q.Orbit)

abbrev members : Axes (q.partition.Label k) := q.labels.select (fun x => q.owner x = k)

abbrev sub : Family where
  K := q.K
  v := q.v
  I := q.partition.Label k
  labels := q.members k
  P := q.partition.sub k
  m x := q.m x.val
  b x := q.b x.val
  l := q.l
  top := q.top

abbrev width := q.labels.size.size

def tag : Fin q.width → Bool :=
  Cube.digits _ ⟨q.rank k.val,(q.labels.number k.val).isLt.trans_le
    (Nat.lt_size_self _).le⟩

theorem tagged : Function.Injective q.tag := by
  intro x y h
  apply Subtype.ext
  apply q.labels.number.injective
  apply Fin.ext
  exact congrArg (@Fin.val (2 ^ q.width)) ((Cube.bijective _).1 h)

end Family
end GI.RAM.Auxiliary.SingleExponential.Lifts
