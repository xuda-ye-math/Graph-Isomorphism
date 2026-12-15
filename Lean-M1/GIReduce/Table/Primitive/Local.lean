import GIReduce.Table.Primitive.Order

/-!
# Recognizing trees that require no residual service

Inspect only the computed hierarchy and permutation images. For these
trees the dialogue is independent of any choice of primitive service.
The price can therefore be checked locally, even when the unused service
has no global polynomial bound.
-/

namespace GI.Tables

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {n m d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (t : Tables.Input G) (hd : 1 ≤ d)

namespace Layer

variable (p : Layer ρ σ) (a b : Fin m) (c : Cells G n)
    (hn : n ≤ t.rows) (hp : (p.children a).action.Primitive)

def LocalCase (k : ℕ) :=
  (p.children a).points.length ≤ d ∨ (p.scan R a t k).isSome = true

instance : Decidable (p.LocalCase R t a k) :=
  inferInstanceAs (Decidable ((p.children a).points.length ≤ d ∨ (p.scan R a t k).isSome = true))

theorem local_iff : p.LocalCase R t a k ↔ (p.children a).points.length ≤ d ∨
    Nat.card (p.children a).action.toPerm.range ≤ limit R t k :=
  or_congr Iff.rfl (p.scan_iff R t a)

include hp in
theorem local_of_points (hd' : 5 ≤ d)
    (h : 97 * (p.children a).points.length ≤ logThreshold d k (t.measure R)) :
    p.LocalCase R t a k := by
  by_cases he : (p.children a).points.length ≤ d
  · exact Or.inl he
  exact Or.inr (p.scan_of_points R t a hd' hp (Nat.lt_of_not_ge he) h)

theorem resolve_same (A B : PrimitiveService r d k) (he : p.LocalCase R t a k) :
    p.resolve R a b c t hd hn hp A = p.resolve R a b c t hd hn hp B := by
  unfold resolve
  split
  · rfl
  rename_i hl
  have hs := he.resolve_left hl
  split
  · rfl
  unfold dispatch
  split
  · rfl
  · rename_i h
    rw [h] at hs
    contradiction

variable (M : PrimitiveService r d k) (f : ∀ q : r.Request R t, q.val.Reply)

theorem resolve_local (he : p.LocalCase R t a k) (hc : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (p.resolve R a b c t hd hn hp M)
      ⟨L ^ 20, L ^ 2, L ^ 13⟩ := by
  have h₂ := two R t r k
  unfold resolve
  split
  · exact Charges.raise (p.within R a b c r t _ hn f hc)
      (Size.up h₂ (bound R t r k 15) (by decide)) (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_left (packet R t r k) _)
  rename_i hl
  have hs := he.resolve_left hl
  have hu := Size.add h₂ (p.search_bound R a t hn r k)
    (show B R t r k ^ 19 ≤ _ from le_rfl)
  apply Charges.raise _ hu le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  unfold dispatch
  split
  · rename_i l h
    exact p.listed_bound R a c _ t hd hn f k (Bounded.representatives_valid h).1 hc
  · rename_i h
    rw [h] at hs
    contradiction

theorem advance_local (hp : ∀ a, (p.children a).action.Primitive)
    (he : ∀ a, p.LocalCase R t a k) (hc : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (p.advance R c t hd hn hp M)
      ⟨m ^ 2 * L ^ 20, m ^ 2 * L ^ 2, L ^ 13⟩ := by
  let L := B R t r k
  have h := Collect.within none (p.visit R c t hd hn hp M) f (pairs m)
    (b := ⟨L ^ 20, L ^ 2, L ^ 13⟩) (size := fun q => q.val.measure R)
    (fun ij _ => p.resolve_local R t hd ij.1 ij.2 c hn (hp ij.1) M f (he ij.1) hc)
  rw [pairs_length] at h
  dsimp only
  rw [advance, Query.Within, Query.requests_bind, Query.requests, List.append_nil,
    Query.localCost_bind, Query.localCost, Nat.add_zero]
  exact h

end Layer

end GI.Tables
