import GIReduce.Bound.LogSquared.Wide.Port
import GIReduce.LogSquared.Tables.PowerComplete

/-!
# Complete permuted-power table algorithms in the two request formats

The underlying factor list and the tree construction are identical.
In the second format every reached request is in the original frame.
Only the trace and reply guarantees are stated here.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

variable {μ : G →* L} {s d b w : ℕ} (R : Numbered b s G)
    (hg : GammaHat d L) (main : CFSG) (h : F.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)

variable {a e : ℕ} (rels : List G) (hrels : listGroup rels = μ.ker)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (hw : CFSG.Scale.outerPower+1 ≤ w)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ e) (hp : 40008 ≤ a)
    (c : Cells G n)

def internalPower : Solver (internalChannel d) (Answer G) :=
  F.cataloguePower ρ R (directPort _ μ hg) main h ha hf hr rels hrels hn ht hw he hp c

theorem internal_rate (f : ∀ j : Internal d, j.Reply)
    (hx : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.internalPower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c
    (x.requests f).length ≤ (n+2)^(routePower a w) ∧
    (∀ j ∈ x.requests f, j.Compact ∧ j.degree ≤ (d+2)^e*(s+1) ∧ j.measure ≤ (j.degree+2)^5) ∧
    Compact s (x.run f) ∧
    ((∀ j ∈ x.requests f, j.Good (f j)) → Exact (x.run f) (Matches ρ (entries c))) := by
  obtain ⟨⟨count,shape⟩,out⟩ := F.catalogue_rate ρ R (directPort _ μ hg)
    main h ha hf hr rels hrels hn ht hw he hp c f hx hs
  exact ⟨count,shape,out⟩

open GI.Faithful.Ordinary
variable {z : Internal d} {A : Frame z} {r : Rules} {v N : ℕ}
    {C : Wide.Base d (Wide.width d v) μ} (room : Wide.Room A r v C N ((d+2)^e))

def framedPower : Query (fun y : Wide.Packet A r v => y.val.Reply) (Answer G) :=
  F.cataloguePower ρ R (room.port hg) main h ha hf hr rels hrels hn ht hw he hp c

theorem framed_rate (f : ∀ y : Wide.Packet A r v, y.val.Reply)
    (hx : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.framedPower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c room
    (x.requests f).length ≤ (n+2)^(routePower a w) ∧
    (∀ y ∈ x.requests f, y.val.sourceDegree ≤ N^3) ∧
    Compact s (x.run f) ∧
    ((∀ y ∈ x.requests f, y.val.Good (f y)) → Exact (x.run f) (Matches ρ (entries c))) := by
  obtain ⟨⟨count,shape⟩,out⟩ := F.catalogue_rate ρ R (room.port hg)
    main h ha hf hr rels hrels hn ht hw he hp c f hx hs
  exact ⟨count,shape,out⟩

/-- The outer recursion counts by the degree of its initial input, not
by its bit measure. The exponent for the number of rows is paid once. -/
theorem framed_trace (f : ∀ y : Wide.Packet A r v, y.val.Reply)
    (hx : Rectangle (entries c)) (hs : Row.Rows μ.ker c)
    {i l : ℕ} (hn' : n+2 ≤ (d+2+z.degree)^i) (hN : N ≤ (d+2+z.degree)^l) :
    let x := F.framedPower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c room
    (x.requests f).length ≤ (d+2+z.degree)^(i*routePower a w) ∧
      ∀ y ∈ x.requests f, d+2+y.val.sourceDegree ≤ (d+2+z.degree)^(max 1 (l*3)+1) := by
  obtain ⟨count,shape,_⟩ :=
    F.framed_rate ρ R hg main h ha hf hr rels hrels hn ht hw he hp c room f hx hs
  refine ⟨count.trans ((Nat.pow_le_pow_left hn' _).trans_eq (pow_mul _ _ _).symm),?_⟩
  intro y hy
  have hb : d+2 ≤ (d+2+z.degree)^1 := by rw [pow_one]; omega
  have hd := (shape y hy).trans ((Nat.pow_le_pow_left hN 3).trans_eq (pow_mul _ l 3).symm)
  exact Tables.Size.plus (by omega) hb hd

end Parts
end Flags
end GI.LogSquared.Star
