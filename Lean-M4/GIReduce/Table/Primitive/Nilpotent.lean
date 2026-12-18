import GITheory.Table.Block.Nilpotent
import GIReduce.Table.Primitive.Payload

/-!
# Tables over nilpotent groups

All primitive sections of the block hierarchy have at most d children.
In particular no image enumeration or large primitive operation is
needed, regardless of the number of rows or colors.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {n d s k : ℕ} {ρ : RightAction G (Fin n)}

theorem Hierarchy.short_nilpotent [Group.IsNilpotent G] (H : Hierarchy ρ)
    (hc : GammaHat d G) : H.Short d := by
  induction H with
  | single => trivial
  | layer p hp hm up ih =>
    exact ⟨fun a => Image.short_of_nilpotent _ (hp a) (hc.subgroup _), ih⟩

namespace Input

variable (R : Numbered d s G) (t : Tables.Input G)

theorem shortHierarchy_nilpotent [Group.IsNilpotent G] : t.shortHierarchy R :=
  (t.shortHierarchy_iff R).mpr fun i => (t.hierarchy R i).short_nilpotent R.classBound

theorem shortHierarchy_pGroup {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G) : t.shortHierarchy R := by
  have := Finite.of_injective R.action R.injective
  have := hp.isNilpotent
  exact t.shortHierarchy_nilpotent R

end Input

namespace Residual

variable {R : Numbered d s G} {t : Tables.Input G} (x : Residual R t k)

theorem no_prime_normal (M : Subgroup (x.p.children x.a).action.toPerm.range) [M.Normal] :
    ¬ (Nat.card M).Prime :=
  fun hp => x.large.not_ge
    (Image.short_of_prime_normal _ x.primitive (R.classBound.subgroup _) M hp)

theorem not_nilpotent : ¬ Group.IsNilpotent (x.p.children x.a).action.toPerm.range :=
  fun _ => x.large.not_ge
    (Image.short_of_nilpotent_image _ x.primitive (R.classBound.subgroup _))

end Residual

end GI.Tables

namespace GI.Graph.Payload

open GI.Faithful GI.Tables

variable {d : ℕ} {p : Parameters} (w : Payload) (h : GammaHat d w.baseGroup)
    (hd : 5 ≤ d) (S : Services p d) (e k : ℕ)

theorem automatic_nilpotent [Group.IsNilpotent w.baseGroup] (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d :=
  w.automatic_cost h hd S e k
    ((w.table h).available_of_short _ ((w.table h).shortHierarchy_nilpotent _)) hc hp

theorem automatic_pGroup {q : ℕ} [Fact q.Prime] (hq : IsPGroup q w.baseGroup)
    (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d :=
  w.automatic_cost h hd S e k
    ((w.table h).available_of_short _ ((w.table h).shortHierarchy_pGroup _ hq)) hc hp

end GI.Graph.Payload
