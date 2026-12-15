import GIReduce.Table.Label.Solve
import GITheory.Table.Label.Restriction

/-!
# Sparse matching for supplied injection labels

The input consists of generators for U and one representative per
label. Build both pointwise stabilizers on the original permutation
presentation. The table condition concerns actual postcomposition of
sets of injections. Neither the subgroup scheme nor a table of smaller
answers is supplied by the caller.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d n m u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A C : Finset (Fin n)} {U : Subgroup H} {p : Layer ρ σ}
    (S : Scope R H) (r : Rates) (t : Tables.Input G)

def pointwise (ρ : RightAction H (Fin n)) (D : Finset (Fin n)) : Name (ρ.atPoints D) :=
  let all : Name (⊤ : Subgroup H) := ⟨S.base.gens,S.base.generated⟩
  let z := all.restrict S ρ D
  ⟨z.gens,by rw [z.generated,inf_of_le_right le_top]⟩

variable (v : Name U) (ha : Preserves ρ U A) (hc : Preserves ρ U C)

def prepare : Input ρ A (restriction ρ (A ∪ C) U) (restriction ρ C U) (ρ.atPoints C) :=
  ⟨restriction_domain ha hc,(pointwise S ρ (A ∪ C)).join S v,pointwise S ρ C⟩

theorem transporter (hd : Preserves ρ U A) (x y : H) :
    Exact (((pointwise S ρ A).join S v).move S x y)
      {g | post ρ A g '' injections ρ A U x = injections ρ A U y} := by
  apply Eq.trans (Name.move_exact _ _ _ _)
  ext g
  exact (transporter_iff hd x y g).symm

variable (L : Side H I) (B : Side H J) (mode : Policy p u)
    (h : 1 ≤ A.card) (hd : 1 ≤ d) [DecidableEq I] [DecidableEq J] (c : Grid H I J)

def solve : Cmd R r t (Answer H) :=
  let z := prepare S v ha hc
  .charge ((v.gens.length + 1) * z.scale S r t L B m u ^ 34)
    (z.solve S r t L B mode h hd c)

variable (f : Replies R r t)

theorem solve_exact (hl : Legal ρ (A ∪ C) C U L) (hb : Legal ρ (A ∪ C) C U B)
    (ht : Rectangle (values c))
    (hm : ∀ ⦃i j g⦄, i ∈ L.rows → j ∈ B.rows → g ∈ values c i j →
      post ρ (A ∪ C) g '' injections ρ (A ∪ C) U (L.label i) =
        injections ρ (A ∪ C) U (B.label j))
    (hv : Valid f (solve S r t v ha hc L B mode h hd c)) :
    Exact ((solve S r t v ha hc L B mode h hd c).run f) (Match L B (values c)) := by
  have he := ha.union hc
  exact (prepare S v ha hc).solve_exact S r t L B mode h hd c f
    ⟨hl.separated he,hb.separated he,hl.same hc,hb.same hc,ht,
      fun _ _ _ hi hj hg => (transporter_iff he _ _ _).mp (hm hi hj hg)⟩ hv

theorem solve_compact : Compact s ((solve S r t v ha hc L B mode h hd c).run f) :=
  (prepare S v ha hc).solve_compact S r t L B mode h hd c f

omit [Group H] in
private theorem prepare_bound (program : Cmd R r t (Answer H)) (a b : ℕ)
    (h₂ : 2 ≤ a) (hi : Query.Within (fun q => q.val.measure R) f program ⟨a ^ 42,a ^ 41,a ^ 26⟩) :
    Query.Within (fun q => q.val.measure R) f (.charge (b * a ^ 34) program)
      ⟨(a+b) ^ 43,(a+b) ^ 41,(a+b) ^ 26⟩ := by
  have he := Size.mul (Size.one (Nat.le_add_left b a)) (Nat.pow_le_pow_left (Nat.le_add_right a b) 34)
  exact Charges.raise (Charges.charge _ hi)
    (Size.plus (h₂.trans (Nat.le_add_right a b)) he (Nat.pow_le_pow_left (Nat.le_add_right a b) 42))
    (Nat.pow_le_pow_left (Nat.le_add_right a b) 41) (Nat.pow_le_pow_left (Nat.le_add_right a b) 26)

theorem solve_within (hz : Small s c) :
    let W := (prepare S v ha hc).scale S r t L B m u + (v.gens.length + 1)
    Query.Within (fun q => q.val.measure R) f (solve S r t v ha hc L B mode h hd c)
      ⟨W ^ 43, W ^ 41, W ^ 26⟩ := by
  let z := prepare S v ha hc
  exact prepare_bound r t f _ _ _ (z.validScale S r t L B m u).two
    (z.solve_within S r t L B mode h hd c f hz)

end GI.Tables.Label
