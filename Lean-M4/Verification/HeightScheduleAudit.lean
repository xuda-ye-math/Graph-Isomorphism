import GIReduce.Bound.Height.Factors.Frame

/-!
# Audit of the height-reducing witness on an arbitrary internal frame

The statements include empty slots and trivial factors. No size
bound on the preimage of the ambient group is needed.
-/

namespace GI.Verify.HeightSchedule

open GI.Faithful GI.Faithful.Ordinary GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem separates :
    let I := (F.partSlice (some false)).group
    let II := (F.partSlice (some true)).group
    let A := (F.partSlice none).group
    I ⊔ II ⊔ A = F.witnessSlice.group ∧ I ⊓ (II ⊔ A) = j.cover.denominator ∧
    (I ⊔ II) ⊓ A = j.cover.denominator ∧
    Group.IsPerfect (I.map j.cover.project) ∧ Group.IsPerfect (II.map j.cover.project) ∧
    IsMulCommutative (A.map j.cover.project) :=
  ⟨F.scheduled_sum,F.scheduled_meet,F.scheduled_center,F.part_perfect false,
    F.part_perfect true,F.part_abelian⟩

theorem descends (h : j.cover.denominator < F.kernel) :
    j.cover.denominator < F.witnessSlice.group ∧
    height (F.kernel ⧸ F.witnessOnKernel) < F.kernelHeight :=
  ⟨F.witness_strict h,(F.upper_drop h).trans_eq F.kernelHeight_eq.symm⟩

theorem numbering (i : Fin F.m) :
    let e := F.factors i
    e.maps.length ≤ Nat.log 2 (Nat.card (F.Part i)) ∧
    Nonempty (commutator (GI.Height.terminal (F.Part i)) ≃* (∀ t, e.target t)) :=
  ⟨F.factors_bound i,⟨F.factorProduct i⟩⟩

theorem transport (g : j.cover.group) (i : Fin F.m) :
    let e := F.factors i
    let t := F.factorTransport g i
    Function.Bijective t.slots ∧ ∀ k (x : F.localWitness i),
      t.value k (e.p k x) = (F.factors (F.slots g i)).p (t.slots k) (F.witnessIso g i x) :=
  ⟨(F.factorTransport g i).slots.bijective,(F.factorTransport g i).exact⟩

#print axioms separates
#print axioms descends
#print axioms numbering
#print axioms transport
#print axioms GI.Faithful.Ordinary.Frame.factorTransport

end GI.Verify.HeightSchedule
