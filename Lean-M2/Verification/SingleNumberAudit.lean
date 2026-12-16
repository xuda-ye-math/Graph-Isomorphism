import GIMachine.First.Affine.Single.Number.Result
import GIMachine.Graph.Rooted.Formula.Vector

/-!
# Audit of a fully marked numbered column

The tests expose the effect on a tagged point and its parent, check
the mask for every entry, and compile all five marking fields into
one register with the public vector and permutation codecs.
-/

noncomputable section

namespace GI.Verification.SingleNumber

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.Tables.Label GI.Tables.Label.Columns

section Layer

variable {a n : ℕ} (z : Chart.Job) (hs : z.Small a) (τ : RightAction z.x.P (Fin n))
    (hb : z.B.group ≤ τ.toPerm.ker) (p : Fin n)

theorem independent {k : ℕ} (ρ : RightAction z.x.P (Fin k))
    (hc : z.B.group ≤ ρ.toPerm.ker) (q : Fin k) :
    ((z.smallColumn hs).correct τ hb p z.hd).toMarking =
      ((z.smallColumn hs).correct ρ hc q z.hd).toMarking := rfl

theorem full :
    (Single.Number.marks z hs τ hb p).active.card = z.w.reps.length * z.w.order ∧
    (Single.Number.marks z hs τ hb p).points.toPerm.ker =
      ChiefStep.centralizer z.B.group z.U.group := by
  refine ⟨?_,(z.smallColumn hs).space.exact⟩
  rw [Single.Number.active, Finset.card_univ, Fintype.card_fin]
  rfl

theorem read (g : z.x.P) (i : z.w.Index) (u : Fin z.w.order) (tail : Bits) :
    let M := Single.Number.marks z hs τ hb p
    field ((Codec.nat.vector M.n).put (fun y => (M.layer.parent y).val))
      ((tag i u).val + 1) = i.val ∧
    field ((Codec.nat.vector M.n).put (fun y => Image.bit (y ∈ M.active)))
      ((tag i u).val + 1) = 1 ∧
    lookup (tag i u).val ((Codec.permutation M.n).put (M.points.toPerm g) ++ tail) =
      some ((tag (z.destination i g⁻¹)
        (z.numbered (z.normalizer i g⁻¹) (z.fixed i g⁻¹) u)).val + 1) ∧
    M.parents.toPerm g i = z.destination i g⁻¹ := by
  let M := Single.Number.marks z hs τ hb p
  let y : Fin M.n := tag i u
  refine ⟨?_,?_,?_,Single.Number.cluster z hs τ hb p g i⟩
  · exact (field_vector (fun t => (M.layer.parent t).val) y).trans
      (congrArg Fin.val (Single.Number.parent z hs τ hb p i u))
  · exact (field_vector (fun t => Image.bit (t ∈ M.active)) y).trans
      (Image.bit_true (Finset.mem_univ _))
  · exact (lookup_perm (M.points.toPerm g) y tail).trans
      (congrArg (fun t : Fin M.n => some (t.val + 1)) (Single.Number.point z hs τ hb p g i u))

end Layer

section Execution

def fields {G : Type} [Group G] (M : Marking G) (g : G) :=
  Codec.nat.put M.n ++ (Codec.nat.put M.m ++
    ((Codec.nat.vector M.n).put (fun y => (M.layer.parent y).val) ++
    ((Codec.nat.vector M.n).put (fun y => Image.bit (y ∈ M.active)) ++
    (Codec.permutation M.n).put (M.points.toPerm g))))

variable {α : Type} {Γ : Context α}

theorem encoded {G : α → Type} [∀ i, Group (G i)] (M : ∀ i, Marking (G i))
    (g : ∀ i, G i) (h : Single.Marked Γ M g) : Word Γ (fun i => fields (M i) (g i)) :=
  h.n.put.append (h.m.put.append
    ((Word.vector h.n (f := fun i y => ((M i).layer.parent y).val) h.parent).append
      ((Word.vector h.n (f := fun i y => Image.bit (y ∈ (M i).active)) h.active).append
        (Scan.table (p := fun i => (M i).points.toPerm (g i)) h.n h.move))))

theorem execution {a : ℕ} (z : α → Chart.Job) (hz : Chart.Seeded Γ z)
    (hs : ∀ i, (z i).Small a) (ho : Num Γ (fun i => (z i).w.order))
    {n : α → ℕ} (τ : ∀ i, RightAction (z i).x.P (Fin (n i)))
    (hb : ∀ i, (z i).B.group ≤ (τ i).toPerm.ker) (p : ∀ i, Fin (n i))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val)) (L : Layout Γ) :
    ∃ (P : Program) (A k : ℕ), ∀ (s : State) (i : α) (b : ℕ),
      (∀ j, s.reg (L.reg j) = Γ.val j i) →
      (∀ j, (Γ.val j i).length ≤ b) →
      (∀ j, L.base ≤ j → s.reg j = []) →
      ∃ steps, Executes P s (s.set L.dst
        (fields (((z i).smallColumn (hs i)).correct (τ i) (hb i) (p i) (z i).hd).toMarking
          (g i) ++ s.reg L.dst)) steps ∧ steps ≤ A * (b+1)^k :=
  Word.compile (encoded _ _ (Single.number.run z hz hs ho τ hb p g hg))
    L.reg L.dst L.base L.below L.output L.apart

end Execution

#print axioms Single.Number.active
#print axioms Single.Number.parent
#print axioms Single.Number.point
#print axioms Single.Number.cluster
#print axioms Single.Number.orbit
#print axioms Single.Number.numbered
#print axioms Single.Number.parent_num
#print axioms Single.Number.move_num
#print axioms Single.number
#print axioms independent
#print axioms full
#print axioms read
#print axioms encoded
#print axioms execution

end GI.Verification.SingleNumber
