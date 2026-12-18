import GIReduce.Position.Batches.Exact
import GIReduce.Position.Batches.Mixed
import GIReduce.Position.Batches.Regular

/-!
# Exact mixed transport on a faithful wreath subgroup

The assumptions on the relaxed answer are inclusion of every exact
transporter and a source correction on each small perfect subgroup.
The kernel generators are computed from the input. Group selection is
separate from the linear requests. Its existence follows from the
proved residual bound, with no primitive-order hypothesis.
-/

noncomputable section

namespace GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite WreathAction

universe v

variable {S H F V A : Type*} [Group S] [Group H] [Field F] [AddCommGroup V] [Module F V]
  [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
  {G X : Type v} [Group G] [Fintype X] [Fintype G] (f : S →* Wreath G X)
  (hf : Function.Injective f) {t : ℕ}

abbrev Stage (f : S →* Wreath G X) (t : ℕ) :=
  Selection ((slots f).kernel t) (2^(245*Fintype.card X)) (Nat.card (X × G) * Nat.card (X × G))

include hf in
theorem stage_exists (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (localMap f x).range ≤ 2^t) : Nonempty (Stage f t) := by
  let : Finite S := Finite.of_injective f hf
  exact selection_exists f (card_le_degree_pow _ (domains_faithful f hf)) ht hx hl

variable [DecidableEq X] [DecidableEq G] [DecidableEq S]
    (C : Stage f t) (xs : List X) (gs : List G) (hx : ∀ x, x ∈ xs) (hg : ∀ g, g ∈ gs)
    (s : List S) (ρ : ProjectiveRight F H V) {n m : ℕ}
    (b : Basis (Fin n) F V) (a : Basis (Fin m) F A) (x y : V)
    (p : S →* H) (z : H)

def restoration : Query
    (LinearQuestion.Reply (F := F) (H := C.T) (V := End F V) (P := X × G))
    (Option (GeneratorCoset H)) :=
  C.plan (domains f) (xs ×ˢ gs) (domains_faithful f hf)
    (fun q => List.mem_product.mpr ⟨hx q.1,hg q.2⟩)
    ρ b (cyclicRows a x) (cyclicRows a y) p z s (supportGenerators f xs gs t s)

variable (service : ∀ q : LinearQuestion F C.T (End F V) (X × G), q.Reply)

theorem restoration_size (hs : listGroup s = ⊤) :
    let plan := restoration f hf C xs gs hx hg s ρ b a x y p z
    let d := Nat.card (X × G)
    (plan.requests service).length ≤ 2^(245*Fintype.card X) ∧
    (∀ q ∈ plan.requests service, q.generators.length ≤ d*d ∧ q.dimension = n*n ∧
      q.source.length = m*n ∧ q.target.length = m*n) ∧
    (∀ c, plan.run service = some c → c.generators.length ≤ d*d) := by
  have hk := supportGenerators_correct f xs gs t s hf hx hg hs
  refine ⟨C.plan_count _ _ _ _ _ _ _ _ _ _ _ _ _ hs hk,?_,fun _ h => C.plan_length _ _ _ _ _ _
    _ _ _ _ _ _ _ h⟩
  intro q hq
  rw [restoration, Selection.plan_requests] at hq
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
  simpa only [cyclicRows_length] using C.question_size (domains f) (xs ×ˢ gs)
    (domains_faithful f hf) (fun q => List.mem_product.mpr ⟨hx q.1,hg q.2⟩)
    ρ b (cyclicRows a x) (cyclicRows a y) p z r

theorem restoration_correct (hs : listGroup s = ⊤)
    (hc : ∀ g v (r : A), ρ.act g (op r • v) = op r • ρ.act g v)
    (hfix : SmallFix f ρ p A t x) (hrelax : mixedSet ρ A x y ⊆ RightSet p.range z) :
    answers ((restoration f hf C xs gs hx hg s ρ b a x y p z).run service) =
      mixedSet ρ A x y := by
  rw [restoration, Selection.plan_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    (supportGenerators_correct f xs gs t s hf hx hg hs) (kernel_fixes f ρ p a hc hf hfix),
    ← mixedSet_eq ρ a hc]
  exact Set.inter_eq_self_of_subset_right hrelax

end GI.Position.Batches
