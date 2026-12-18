import GITheory.FPT.Classification
import GIReduce.Abelian.Preliminary.Split.Assemble
import GIReduce.Abelian.Preliminary.Split.Cheap
import GIReduce.Abelian.Preliminary.Split.Price

/-!
# A split request over an arbitrary permutation chart

The branch tag determines whether the ordinary test has one copy
of the ambient cover or two. On both branches only a constant number
of stages is visited, and the center query is charged separately.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful GI.FiniteAlgebra.Transport Subgroup

inductive Plan {H : Type} (r : Request H)
  | single (p : Query (@Stage.Reply H H H) r.Reply)
  | paired (p : Query (@Stage.Reply H H (H × H)) r.Reply)

namespace Plan

variable {H : Type} {G : Type*} [Group H] [Group G] {r : Request H}

def Scheduled : Plan r → Prop
  | .single p => ∀ f, Stage.Schedule (p.requests f) ∧ p.localCost f = 0
  | .paired p => ∀ f, Stage.Schedule (p.requests f) ∧ p.localCost f = 0

def Correct (q : H →* G) (Z : Subgroup G) : Plan r → Prop
  | .single p => Spec r q Z p
  | .paired p => Spec r q Z p

end Plan

namespace Batch

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} {C : Cover.Chart H Q I n} (B : Batch C)
variable [DecidableEq I] [DecidableEq Q] (r : Request H)

def run : Plan r :=
  if B.selected then .paired (B.script r) else .single (convert C.invisible r)

theorem run_schedule : (B.run r).Scheduled := by
  rw [run]
  split
  · exact B.schedule r
  exact convert_schedule C.invisible r

variable {J : I → Type} [∀ i, Group (J i)]
    {G : Type*} [Group G] {R : ∀ i, Subgroup (J i)}
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, ↥(R i))}
    (h : C.Valid q π e)

variable {B h} {β : ∀ i, (B.row i).H →* J i} (a : B.Valid h β)
    [∀ i, Finite (J i)] [Fintype I]
    (m : Aggregate.Transports π e) (t : Aggregate.Pairs R)

include a m t

theorem Valid.run_exact : ∃ Z : Subgroup G, IsMulCommutative Z ∧ (B.run r).Correct q Z := by
  rw [run]
  split
  next selected =>
    obtain ⟨E,_,ha,hle⟩ := a.accepted t selected
    let F := fun i => (E i).subgroupOf (R i)
    refine ⟨product π e (Direct.centers F),?_,a.script_spec r m ha hle⟩
    rw [← center_product]
    exact le_centralizer_iff_isMulCommutative.mp (le_trans inf_le_right
      (centralizer_le (show (product π e F ⊓ centralizer (product π e F : Set G) :
        Subgroup G) ≤ product π e F from inf_le_left)))
  exact ⟨⊥,inferInstance,convert_spec _ _ _ h.denominator⟩

variable [∀ i, (R i).Normal]

theorem Valid.run_charged (main : GI.CFSG.Factors)
    {v : I → ℕ} (p : ∀ i, Admissible (J i) (v i)) :
    (B.selected = false ∧ Cheap (fun i => ↥(R i)) v ∧
      ∀ r : Request H, (B.run r).Correct q ⊥) ∨
    (B.selected = true ∧
      ∃ E : ∀ i, Subgroup (J i), ∃ _ : ∀ i, (E i).Characteristic,
        (∀ i, Heavy.Accept (E i)) ∧ (∀ i, E i ≤ R i) ∧
        Charges v (fun i => (E i).subgroupOf (R i)) ∧
        ∀ r : Request H, (B.run r).Correct q
          (product π e (Direct.centers (fun i => (E i).subgroupOf (R i))))) := by
  cases hs : B.selected with
  | false =>
    refine Or.inl ⟨rfl,a.rejected t main p hs,fun r => ?_⟩
    rw [run,ite_eq_right (fun he => Bool.false_ne_true (hs.symm.trans he))]
    exact convert_spec _ _ _ h.denominator
  | true =>
    obtain ⟨E,hE,ha,hle,hc⟩ := a.charges t main p hs
    refine Or.inr ⟨rfl,E,hE,ha,hle,hc,fun r => ?_⟩
    rw [run,ite_eq_left hs]
    exact a.script_spec r m ha hle

end Batch
end GI.Abelian.Preliminary.Split
