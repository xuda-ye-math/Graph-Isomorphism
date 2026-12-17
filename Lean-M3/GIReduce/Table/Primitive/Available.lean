import GIReduce.Table.Primitive.Local

/-!
# Whole hierarchies decided by local tests

The Boolean test is independent of table cells, earlier replies and the
candidate primitive service. Equality of programs holds before a reply
function is chosen. The price proof needs no global primitive price.
-/

namespace GI.Tables

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {n m d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (t : Tables.Input G) (hd : 1 ≤ d)

theorem Layer.advance_same (p : Layer ρ σ) (c : Cells G n) (hn : n ≤ t.rows)
    (hp : ∀ a, (p.children a).action.Primitive) (A B : PrimitiveService r d k)
    (he : ∀ a, p.LocalCase R t a k) :
    p.advance R c t hd hn hp A = p.advance R c t hd hn hp B := by
  have h : p.visit R c t hd hn hp A = p.visit R c t hd hn hp B := by
    funext ij
    exact p.resolve_same R t hd ij.1 ij.2 c hn _ A B (he ij.1)
  rw [Layer.advance, Layer.advance, h]

namespace Hierarchy

def available (k : ℕ) : {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ → Bool
  | _, _, .single _ => true
  | _, _, .layer p _ _ up => decide (∀ a, p.LocalCase R t a k) && available k up

variable (H : Hierarchy ρ)

theorem available_layer (p : Layer ρ σ) (hp : ∀ a, (p.children a).action.Primitive)
    (hm : m < n) (up : Hierarchy σ) :
    (layer p hp hm up).available R t k ↔
      (∀ a, p.LocalCase R t a k) ∧ up.available R t k := by
  rw [available, Bool.and_eq_true, decide_eq_true_eq]

theorem available_of_short (h : H.Short d) : H.available R t k := by
  induction H with
  | single => rfl
  | layer p hp hm up ih =>
    rw [Short] at h
    exact (available_layer _ _ _ _ _ _).mpr ⟨fun a => Or.inl (h.1 a), ih h.2⟩

theorem available_of_points (hd' : 5 ≤ d) (h : 97 * n ≤ logThreshold d k (t.measure R)) :
    H.available R t k := by
  induction H with
  | single => rfl
  | layer p hp hm up ih =>
    rw [available_layer]
    exact ⟨fun a => p.local_of_points R t a (hp a) hd'
      (le_trans (Nat.mul_le_mul_left _ (p.count_le a)) h),
      ih (le_trans (Nat.mul_le_mul_left _ p.parent_count) h)⟩

variable (hn : n ≤ t.rows) (c : Cells G n)

theorem run_same (A B : PrimitiveService r d k) (he : H.available R t k) :
    H.run R t hd A hn c = H.run R t hd B hn c := by
  induction H with
  | single => rfl
  | layer p hp hm up ih =>
    rw [available_layer] at he
    rw [run, run, p.advance_same R t hd c hn hp A B he.1]
    exact congrArg _ (funext fun z => ih (le_trans p.parent_count hn) z he.2)

variable (M : PrimitiveService r d k) (f : ∀ q : r.Request R t, q.val.Reply)

theorem run_local (he : H.available R t k) (hs : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (H.run R t hd M hn c)
      ⟨H.visits * L ^ 20, H.visits * L ^ 2, L ^ 13⟩ := by
  induction H with
  | single =>
    dsimp only
    rw [run, visits, Nat.one_mul]
    refine ⟨?_, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [Query.localCost, Nat.add_zero]
    exact Size.up (two R t r k) (Size.one (op R t r k)) (by decide)
  | layer p hp _ up ih =>
    rw [available_layer] at he
    have hl := p.advance_local R t hd c hn M f hp he.1 hs
    have hu := ih (le_trans p.parent_count hn) _ he.2 (p.advance_compact R c t hd hn hp M f)
    dsimp only
    rw [run, visits, Nat.add_mul, Nat.add_mul]
    exact Charges.bind (k := up.run R t hd M (le_trans p.parent_count hn)) hl hu

end Hierarchy

end GI.Tables
