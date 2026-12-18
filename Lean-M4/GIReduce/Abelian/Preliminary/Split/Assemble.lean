import GIReduce.Abelian.Preliminary.Split.Script
import GIReduce.Abelian.Preliminary.Split.Pack

/-!
# Assembling the successful split branch

The action, residual and center kernels are all recovered from the
containing image presentations. The truth of the answer depends on
the three actual service questions, without directness or a known
top coset for either original input.
-/

namespace GI.Abelian.Preliminary.Split.Batch

open GI.Faithful GI.FiniteAlgebra.Transport Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} {C : Cover.Chart H Q I n} (B : Batch C)
variable [DecidableEq I] [DecidableEq Q] (r : Request H)

def script := dialogue C.top B.action B.residual B.ambient C.view.ρ.toPerm C.view.faithful
  (firstCopy r) r.second

theorem schedule (service : ∀ x : Stage H H (H × H), x.Reply) :
    Stage.Schedule ((B.script r).requests service) ∧ (B.script r).localCost service = 0 :=
  Split.schedule _ _ _ _ _ _ _ _ _

variable {J : I → Type} [∀ i, Group (J i)]
    {G : Type*} [Group G] {R : ∀ i, Subgroup (J i)}
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, ↥(R i))}
    (h : C.Valid q π e)

variable {B h} {β : ∀ i, (B.row i).H →* J i} (a : B.Valid h β)
    [∀ i, Finite (J i)] [Finite I]
    {E : ∀ i, Subgroup (J i)} [∀ i, (E i).Normal]
    (m : Aggregate.Transports π e) (ha : ∀ i, Heavy.Accept (E i))
    (hle : ∀ i, E i ≤ R i)

include a m ha hle

theorem Valid.script_spec :
    Spec r q (product π e (Direct.centers (fun i => (E i).subgroupOf (R i)))) (B.script r) := by
  let F := fun i => (E i).subgroupOf (R i)
  have : (product π e F).Normal := m.accepted ha
  have : (product π e (Direct.centers F)).Normal := m.centers ha
  let f := (joint π e F).comp q
  let g := (residualMap π e F).comp q
  let z := (residualMap π e (Direct.centers F)).comp q
  have hf : Presents q f (joint π e F) := fun _ _ => Iff.rfl
  have hg : Presents q g (residualMap π e F) := fun _ _ => Iff.rfl
  have hz : Resolves q z (product π e (Direct.centers F)) := by
    intro x y
    change residualMap π e (Direct.centers F) (q x) =
      residualMap π e (Direct.centers F) (q y) ↔ _
    rw [quotient_agree,residualMap,QuotientGroup.ker_mk']
  have hL : listGroup B.residual = g.ker := by
    rw [(presents_iff q g _).mp hg,residualMap,QuotientGroup.ker_mk']
    exact a.residual_eq ha
  have hθ : ∀ x y, f x = f y → C.top x = C.top y := by
    rw [h.top]
    exact fun x y he => congrArg Prod.fst he
  refine ⟨fun s => (B.schedule r s).1,fun s => (B.schedule r s).2,?_⟩
  intro s hs
  have he := correct C.top B.action B.residual B.ambient C.view.ρ.toPerm C.view.faithful
    (firstCopy r) r.second s f g z (a.action_eq ha hle) hθ q _ hL B.generated hz
    (Aggregate.separates f g z q hf hg hz) hs
  rw [firstCopy_image] at he
  exact he

end GI.Abelian.Preliminary.Split.Batch
