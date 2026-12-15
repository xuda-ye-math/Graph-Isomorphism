import GIReduce.Table.Primitive.Base

/-!
# Solvable row actions with polynomial orbit sizes

If every orbit has at most (d + 2)^c points, then search with k + 1 ≥ c²
covers every primitive image of a solvable input. No bound on the total
number of orbits is required. Conversely a residual image still in that
degree range has no nontrivial solvable normal subgroup.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s k n m c : ℕ} {ρ : RightAction G (Fin n)}
    {σ : RightAction G (Fin m)} (R : Numbered d s G) (t : Tables.Input G)

namespace Layer

variable (p : Layer ρ σ) (a : Fin m) (hn : n ≤ t.rows) (hp : (p.children a).action.Primitive)
    (hl : (p.children a).points.length ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1)

include hn hp hl hk

theorem local_of_solvable_normal (M : Subgroup (p.children a).action.toPerm.range)
    [M.Normal] [Group.IsSolvable M] (hm : M ≠ ⊥) : p.LocalCase R t a k :=
  p.local_of_window R t a hn hp (Image.base_of_solvable_normal _ hp M hm)
    (window_of_degree hl hk)

theorem local_of_solvable [Group.IsSolvable G] : p.LocalCase R t a k :=
  p.local_of_window R t a hn hp (Image.base_of_solvable _ hp) (window_of_degree hl hk)

end Layer

theorem Hierarchy.available_solvable [Group.IsSolvable G] (H : Hierarchy ρ)
    (hn : n ≤ t.rows) (hl : n ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1) : H.available R t k := by
  induction H with
  | single => rfl
  | layer p hp hm up ih =>
    rw [available_layer]
    exact ⟨fun a => p.local_of_solvable R t a hn (hp a) ((p.count_le a).trans hl) hk,
      ih (p.parent_count.trans hn) (p.parent_count.trans hl)⟩

theorem Input.available_solvable [Group.IsSolvable G]
    (hl : ∀ i, (t.orbit R i).rows ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1) : t.Available R k :=
  fun i => (t.hierarchy R i).available_solvable R t (Forest.orbit_le R t i) (hl i) hk

namespace Residual

variable {R t} (x : Residual R t k)

theorem large_of_solvable_normal (M : Subgroup (x.p.children x.a).action.toPerm.range)
    [M.Normal] [Group.IsSolvable M] (hm : M ≠ ⊥) (hk : c ^ 2 ≤ k + 1) :
    (d + 2) ^ c < (x.p.children x.a).points.length := by
  by_contra! h
  exact (x.above_window (Image.base_of_solvable_normal _ x.primitive M hm)).not_ge
    (window_of_degree h hk)

theorem solvable_normal_bot (hl : (x.p.children x.a).points.length ≤ (d + 2) ^ c)
    (hk : c ^ 2 ≤ k + 1) (M : Subgroup (x.p.children x.a).action.toPerm.range)
    [M.Normal] [Group.IsSolvable M] : M = ⊥ := by
  by_contra hm
  exact (x.large_of_solvable_normal M hm hk).not_ge hl

end Residual

end GI.Tables

namespace GI.Graph.Payload

open GI.Faithful GI.Tables

variable {c d : ℕ} {p : Parameters} (w : Payload) (h : GammaHat d w.baseGroup)
    (hd : 5 ≤ d) (S : Services p d) (e k : ℕ)

theorem automatic_solvable [Group.IsSolvable w.baseGroup]
    (hl : ∀ i, ((w.table h).orbit (w.base h) i).rows ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1)
    (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d :=
  w.automatic_cost h hd S e k ((w.table h).available_solvable _ hl hk) hc hp

theorem automatic_solvable_small [Group.IsSolvable w.baseGroup]
    (hl : w.x ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1) (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d :=
  w.automatic_solvable h hd S e k
    (fun i => (Forest.orbit_le (w.base h) (w.table h) i).trans hl) hk hc hp

end GI.Graph.Payload
