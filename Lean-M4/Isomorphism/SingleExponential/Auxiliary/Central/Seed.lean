import GIReduce.Auxiliary.SingleExponential.Central.Reduction
import Isomorphism.SingleExponential.Auxiliary.Forest.Inspect

/-!
# The seed of a charged inspection

The normal subgroup reduction needs only one subgroup. Use the
inspector's membership predicate directly to compute its Schreier
generators without materializing the comparison packets.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation First.Affine.Chart
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Central GI.Position.Batches
open First.Labels

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)}

namespace Input

variable (v : Input Γ x)
include v

theorem seed (b : ∀ i, Split (x i)) (t : Physical Γ x b) :
    Input Γ (fun i => (b i).seed) := by
  let f := fun i => (action (q i)).comp (x i).K.subtype
  have : ∀ i, Finite (x i).K :=
    fun i => Finite.of_injective (f i) ((faithful _).comp (x i).K.subtype_injective)
  have l : PermList Γ (fun i => (x i).localList.map (f i)) := by
    apply Word.congr v.generators
    intro i
    dsimp only
    rw [← (x i).local_map,List.map_map]
    rfl
  have hb : Num Γ (fun i => 2 ^ (242 * (q i).degree)) :=
    (Cap.fixed_power v.budget 242).congr fun i => by rw [← pow_mul,Nat.mul_comm]
  have m : Seed.Matches Γ (fun i => cosets ((b i).L.subgroupOf (x i).K))
      (fun _ => QuotientGroup.mk 1) f := by
    intro β Δ e k he g r hg hr
    have hn := v.degree.pull e k he
    have ht : Scan.Table Δ (fun i => f (e i) (g i * (r i)⁻¹)) := by
      apply Word.congr (hg.mul (hr.inv hn) hn)
      intro i
      dsimp only
      rw [map_mul,map_inv]
    apply (t.mem e k he (fun i => g i * (r i)⁻¹) ht).congr
    intro i
    exact congrArg bit (propext
      (cosets_iff ((b (e i)).L.subgroupOf (x (e i)).K) (g i) (r i)).symm)
  have z := Solvable.Selection.small_word (fun i => (b i).L.subgroupOf (x i).K)
    f (fun i => (x i).localList) (fun i => (b i).test) (fun i => (b i).mem)
    v.degree hb l (fun i => (b i).index) m
  have g : PermList Γ (fun i =>
      ((b i).partition.gens.map (x i).K.subtype).map (action (q i))) := by
    apply Word.congr z
    intro i
    dsimp only
    rw [List.map_map]
    rfl
  refine ⟨v.degree,v.budget,t.forest,?_⟩
  apply Word.congr (g.compressed v.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Window.compress_map (action (q i)) (faithful _) (q i).D.correct groupMember_spec _)

end Input

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
