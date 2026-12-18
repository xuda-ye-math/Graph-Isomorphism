import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DeltaFrame
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Preparation

/-!
# Additional charges for the exact domain

Per small order screen count the strong list and the transversal
products. Reserve two more strong lists per second-generator candidate
and space for both power tests. When converting generator images, allow
both directions of the fixed-letter test, including its candidate letter
and the three trial letters. Sifting and arithmetic remain group and
coordinate services, as in the other structural ledgers.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Faithful GI.Tables GI.Abelian.Realize

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

attribute [local instance] image_decidable

def smallChartFee (m l : ℕ) :=
  (l + m^2) + (m * 20160 + 20160 * (2 + 2 * (2 + (m+8)^2)))

def chartUnits :=
  2 * smallChartFee (Fintype.card P) (w.imageGenerators (w.orbitRep s O)).length +
    2 * (w.deltaWidth s O ^ 5 * ((w.orbitNumbered s O).gens.length + 1))

theorem smallChart_lists (i : w.Index) {v : ℕ} (c : SmallAlt.Plan v)
    (h : (w.imageDomain i).order (w.imageGenerators i) = v.factorial / 2) :
    let D := w.imageDomain i
    let l := w.imageGenerators i
    let t := ChainElements.chain D l
    (Sift.strongList D.ρ D.points l).length + (ChainElements.products t +
      (ChainElements.read t).length * (2 + 2 * (2 + (Fintype.card (w.exposedFactor i).X + 8)^2))) ≤
      smallChartFee (Fintype.card P) l.length := by
  have hd := (w.exposedFactor i).degree
  let D := w.imageDomain i
  let l := w.imageGenerators i
  have hu := (Sift.strongList_correct D.ρ
    (Sift.isBase_of_faithful _ D.faithful _ D.covers (listGroup l))).2.1
  rw [D.length] at hu
  dsimp only [smallChartFee]
  refine Nat.add_le_add (hu.trans ?_) (Nat.add_le_add ((c.products D l h).trans ?_)
    (Nat.mul_le_mul (c.length D l h) ?_))
  · rw [pow_two]
    exact Nat.add_le_add_left (Nat.mul_le_mul hd hd) _
  · exact Nat.mul_le_mul_right _ hd
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right hd _) _) _)) _

theorem smallChart_pair (i : w.Index) {v : ℕ} (c : SmallAlt.Plan v)
    (a b : w.image i) :
    let D := w.imageDomain i
    let E := SmallAlt.natural v
    (Sift.strongList D.ρ D.points [a,b]).length +
      (Sift.strongList (Paired.action D.ρ E.ρ) (E.points.map Sum.inr ++ D.points.map Sum.inl)
        [(a,c.a),(b,c.b)]).length ≤ 2 * (2 + (Fintype.card (w.exposedFactor i).X + 8)^2) := by
  let D := w.imageDomain i
  have hu := (Sift.strongList_correct D.ρ
    (Sift.isBase_of_faithful _ D.faithful _ D.covers (listGroup [a,b]))).2.1
  rw [D.length,← pow_two] at hu
  dsimp only
  rw [two_mul]
  exact Nat.add_le_add (hu.trans (Nat.add_le_add_left (Nat.pow_le_pow_left
    (Nat.le_add_right _ _) _) _)) (c.sift_length D a b)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def deltaFee := w.orbitFee s O hs hn + (w.orbitFee s O hs hn + w.chartUnits s O)

def deltaPower := max orbitPower 51 + 2

private theorem smallChart_bound {m l n : ℕ} (hn : 16 ≤ n) (hm : m ≤ n^6) (hl : l ≤ n^12) :
    smallChartFee m l ≤ n^23 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn
  have h₈ := (by decide : 8 ≤ 16).trans hn
  have ht := (by decide : 20160 ≤ 16^4).trans (Nat.pow_le_pow_left hn 4)
  have hq := Nat.pow_le_pow_left hm 2
  have hw := Nat.pow_le_pow_left (Size.plus h₂ hm (Size.one h₈)) 2
  rw [← pow_mul] at hw hq
  have hl' := Size.plus h₂ hl hq
  have hs' := Size.mul ht (Size.plus h₂ (Size.one h₂)
    (Size.mul (Size.one h₂) (Size.plus h₂ (Size.one h₂) hw)))
  exact Size.plus h₂ hl' (Size.plus h₂ (Size.mul hm ht) hs')

theorem chartUnits_bound {n : ℕ} (hz : N.Bounds n) (hw : w.deltaWidth s O ≤ n^6) :
    w.chartUnits s O ≤ n^51 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := (by decide : 1 ≤ 2).trans h₂
  have hp := Nat.pow_le_pow_left hz.degree 2
  rw [← pow_mul] at hp
  have hg : (w.imageGenerators (w.orbitRep s O)).length ≤ n^12 := by
    rw [imageGenerators,liftedGenerators,Transport.asMembers,List.length_map,List.length_map,
      List.length_attach]
    exact (w.factorGens_length _).trans hp
  have hm := Nat.pow_le_pow_left hw 5
  rw [← pow_mul] at hm
  have hc := smallChart_bound hz.large hz.degree hg
  have hu := Size.mul hm (Size.plus h₂ ((w.orbitNumbered_le s O).trans hp) (Size.one h₁))
  refine (Size.plus h₂ (Size.mul (Size.one h₂) hc) (Size.mul (Size.one h₂) hu)).trans ?_
  exact Nat.pow_le_pow_right h₁ (by decide)

private theorem triple_bound {s p q m n : ℕ} (h₂ : 2 ≤ s) (hu : m ≤ s^p) (hc : n ≤ s^q) :
    m + (m+n) ≤ s ^ (max p q + 2) := by
  have hv := Size.plus h₂ hu hc
  have hm := hu.trans (Nat.pow_le_pow_right (by omega) ((le_max_left p q).trans (Nat.le_succ _)))
  exact Size.add h₂ hm hv

theorem deltaFee_bound {n a : ℕ} (h : Simple.ExceptionalOrder.{0} d a) (hz : N.Bounds n) :
    w.deltaFee s O hs hn ≤ projectedCap d (orbitScale d a * n) ^ deltaPower := by
  have hu := w.orbitFee_bound s O hs hn h hz
  have hl := Nat.le_mul_of_pos_left n (orbitScale_pos d a)
  have hx : orbitScale d a * n ≤ projectedCap d (orbitScale d a * n) :=
    Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hz' : N.Bounds (orbitScale d a * n) :=
    ⟨hz.large.trans hl,hz.characteristic,hz.degree.trans (Nat.pow_le_pow_left hl _),
      hz.width.trans (Nat.pow_le_pow_left hl _),hz.points.trans (Nat.pow_le_pow_left hl _),
      hz.gens.trans (Nat.pow_le_pow_left hl _)⟩
  have h₂ := (by decide : 2 ≤ 16).trans (hz'.large.trans hx)
  have hh := (w.deltaFrame_bounds s O hs hn h hz).degree
  rw [Fintype.card_fin] at hh
  have hc := (w.chartUnits_bound s O hz' hh).trans (Nat.pow_le_pow_left hx _)
  exact triple_bound h₂ hu hc

end GI.Vector.Affine.Job.Seed
