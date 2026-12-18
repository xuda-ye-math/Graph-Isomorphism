import GIReduce.Table.Label.InducedPrice

/-!
# Any table induced by a small permutation action

Take singleton clusters in the inducing action. No structure of the
row action beyond kernel containment is needed. The cost is a fixed
polynomial in the presentation and row count times a single exponential
in the inducing degree. The inducing group need not act transitively.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n k : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (ρ : RightAction H (Fin n)) (τ : RightAction H (Fin k))

def singletonLayer : Layer ρ ρ := ⟨id,Function.surjective_id,fun _ _ => rfl⟩

theorem singleton_size (i : Fin n) : ((singletonLayer ρ).children i).points.length ≤ 1 := by
  let p := singletonLayer ρ
  rw [← List.toFinset_card_of_nodup (p.children i).distinct,← Finset.card_singleton i]
  exact Finset.card_le_card fun x hx =>
    Finset.mem_singleton.mpr ((p.mem_children i x).mp (List.mem_toFinset.mp hx))

variable (hn : 1 ≤ n) (hk : ρ.toPerm.ker ≤ τ.toPerm.ker) (c : Cells H k)

def induced : Cmd R r t (Answer H) :=
  Orbit.solve S r t hd τ hn (.natural (singleton_size ρ)) hk c

variable (f : Replies R r t)

theorem induced_exact (hc : Compatible τ (entries c)) (hv : Valid f (induced S r t hd ρ τ hn hk c)) :
    Exact ((induced S r t hd ρ τ hn hk c).run f) (Matches τ (entries c)) :=
  Orbit.solve_exact _ _ _ _ _ _ _ _ _ _ hc hv

theorem induced_compact : Compact s ((induced S r t hd ρ τ hn hk c).run f) :=
  Orbit.solve_compact _ _ _ _ _ _ _ _ _ _

theorem induced_within (hc : SmallCells s c) :
    let W := Orbit.basis S r t n k * 2 ^ (3 * n + 3)
    Query.Within (fun q => q.val.measure R) f (induced S r t hd ρ τ hn hk c)
      ⟨W ^ 46,W ^ 43,W ^ 26⟩ :=
  Orbit.solve_within S r t hd τ hn (.natural (singleton_size ρ)) hk c f le_rfl hc

end GI.Tables.Label
