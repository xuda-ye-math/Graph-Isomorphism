import GIReduce.LogSquared.Classical.Sums

/-!
# Implementing the projector and the all-zero branch
-/

namespace GI.LogSquared.Classical.Natural.Sums
open Module Multiplicative

variable {G K V U : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (ρ : G →* (V ≃ₗ[K] V))
    {p : ℕ} [Fact p.Prime] [AddCommGroup U] [Module (ZMod p) U]
    (τ : Multiplicative U →* G) (f : Dual (ZMod p) U) (e : U)
    (rows : Enumeration U) (prime : Enumeration (ZMod p))

def evaluate (x : V) : Plan G V V :=
  (total (fun u => move (τ (ofAdd (u - f u • e))) x) rows.items).bind fun y =>
    total (fun j => delta (τ (ofAdd (j • e))) y) prime.items

theorem evaluate_spec [Fintype U] (x : V) :
    Counted (service ρ) (evaluate τ f e rows prime x) (project (ρ.comp τ) f e x)
      (Fintype.card U * 2 + p*3) := by
  have h := all_spec ρ (fun u => move_spec ρ (τ (ofAdd (u - f u • e))) x) rows
  have a : Counted (service ρ) (total (fun u => move (τ (ofAdd (u - f u • e))) x) rows.items)
      (gather (ρ.comp τ) f e x) (Fintype.card U * 2) := by
    rw [gather_apply]
    exact h
  unfold evaluate
  refine a.bind ?_
  rw [project_apply]
  have b := all_spec ρ (fun j => delta_spec ρ (τ (ofAdd (j • e)))
    (gather (ρ.comp τ) f e x)) prime
  rw [ZMod.card] at b
  exact b.replace (by rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card]; rfl)

def test (x : V) : Plan G V Bool := .ask (.zero x) fun b => .done b.down

def branch (s t : List V) : Plan G V (List V) :=
  (Counted.collect test t).bind fun r => .done (if r.all id then s else t)

theorem branch_spec (s t : List V) :
    Counted (service ρ) (branch s t) (if ∀ y ∈ t, y = 0 then s else t) t.length := by
  have h : ∀ y : V, Counted (service ρ) (test y) (decide (y = 0)) 1 :=
    fun _ => ⟨rfl,le_rfl⟩
  have a := Counted.collect_spec h t
  rw [Nat.mul_one] at a
  exact (a.map (fun r => if r.all id then s else t)).replace (by simp)

def projectList (s : List V) : Plan G V (List V) :=
  (Counted.collect (evaluate τ f e rows prime) s).bind (branch s)

theorem projectList_spec [Fintype U] (s : List V) :
    Counted (service ρ) (projectList τ f e rows prime s)
      (let t := s.map (project (ρ.comp τ) f e)
       if ∀ y ∈ t, y = 0 then s else t)
      (s.length*(Fintype.card U*2+p*3+1)) := by
  rw [Nat.mul_add _ _ 1,Nat.mul_one]
  refine (Counted.collect_spec (evaluate_spec ρ τ f e rows prime) s).bind ?_
  have h := branch_spec ρ s (s.map (project (ρ.comp τ) f e))
  rw [List.length_map] at h
  exact h

end GI.LogSquared.Classical.Natural.Sums

