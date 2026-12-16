import GITheory.Group.Height.Outer.Geck.Bruhat.SplitHeight

/-!
# Verification of the abstract Bruhat and height estimates

These tests state the permutation and rank-one conditions separately,
spell out the normalizers and both cells, and expand the final height
conclusion for all subgroups of the outer group.
-/

namespace GI.Verification.GeckBruhatAudit

open GI.Geck.Bruhat GI.Height Subgroup

section Abstract

variable {G ι : Type*} [Group G] (D : Datum G ι)

theorem bruhat
    (inv : ∀ i, D.neg (D.neg i) = i)
    (sign : ∀ i, D.pos (D.neg i) ↔ ¬ D.pos i)
    (pos : ∀ i : D.simple, D.pos i)
    (le : D.H ≤ D.N)
    (ker : ∀ n : D.N, D.σ n = 1 ↔ n.val ∈ D.H)
    (neg : ∀ n : D.N, ∀ i, D.σ n (D.neg i) = D.neg (D.σ n i))
    (act : ∀ n : D.N, ∀ i, (D.X i).map (MulAut.conj n.val).toMonoidHom = D.X (D.σ n i))
    (stab : ∀ n : D.N, (∀ i, D.pos i → D.pos (D.σ n i)) → n.val ∈ D.H)
    (flip : ∀ i : D.simple, D.σ (D.rep i) i = D.neg i)
    (pres : ∀ (i : D.simple) (j : ι), D.pos j → j ≠ i → D.pos (D.σ (D.rep i) j))
    (comm : ∀ (i : D.simple) (j : ι), D.pos j → j ≠ i →
      ⁅D.X i, D.X j⁆ ≤ ⨆ k, ⨆ _ : D.pos k, ⨆ _ : k ≠ i.val, D.X k)
    (rank : ∀ (i : D.simple) (x : G), x ∈ D.X (D.neg i) → x ≠ 1 →
      ∃ a ∈ D.X i, ∃ h ∈ D.H, ∃ b ∈ D.X i, x = a * (D.rep i).val * h * b)
    (gen : Subgroup.closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = ⊤) :
    (∀ x : G, x ∈ D.B ↔ ∃ u ∈ D.U, ∃ h ∈ D.H, x = u*h) ∧
    (∀ g : G, ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u*n*v) ∧
    (∀ g : G, ∃ b ∈ D.B, ∃ n ∈ D.N, ∃ c ∈ D.B, g = b*n*c) ∧
    (⨆ i, D.X i) = ⊤ := by
  have h : D.Laws := ⟨inv,sign,pos,le,ker,neg,act,stab,flip,pres,comm,rank⟩
  exact ⟨fun _ => D.mem_B h,D.cells h gen,D.double_cosets h gen,D.generation gen⟩

theorem normalizer_and_opposite
    (inv : ∀ i, D.neg (D.neg i) = i)
    (sign : ∀ i, D.pos (D.neg i) ↔ ¬ D.pos i)
    (le : D.H ≤ D.N)
    (ker : ∀ n : D.N, D.σ n = 1 ↔ n.val ∈ D.H)
    (neg : ∀ n : D.N, ∀ i, D.σ n (D.neg i) = D.neg (D.σ n i))
    (act : ∀ n : D.N, ∀ i, (D.X i).map (MulAut.conj n.val).toMonoidHom = D.X (D.σ n i))
    (stab : ∀ n : D.N, (∀ i, D.pos i → D.pos (D.σ n i)) → n.val ∈ D.H)
    (cells : ∀ g : G, ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u*n*v)
    (ne : ∀ i, D.X i ≠ ⊥)
    (sep : ∀ i, ¬ D.pos i → Disjoint (D.X i) D.U)
    (comm : ∀ a ∈ D.H, ∀ b ∈ D.H, a*b = b*a)
    (fixed : ∀ x ∈ D.U, (∀ h ∈ D.H, h*x = x*h) → x = 1) :
    normalizer (D.U : Set G) = D.U ⊔ D.H ∧
    ∀ g : G, Disjoint (D.U.map (MulAut.conj g).toMonoidHom) D.U →
      D.H ≤ normalizer (D.U.map (MulAut.conj g).toMonoidHom) →
      D.U.map (MulAut.conj g).toMonoidHom = ⨆ i, ⨆ _ : ¬ D.pos i, D.X i := by
  have h : D.ActionLaws := ⟨inv,sign,le,ker,neg,act,stab⟩
  exact ⟨D.normalizer_of_action h ⟨ne,sep⟩ cells,
    D.unique_opposite_of_action h ⟨ne,sep⟩ comm fixed cells⟩

theorem subgroup (h : D.Laws) (K : Subgroup G) (hN : D.N ≤ K) (hx : ∀ i, D.X i ≤ K)
    (gen : Subgroup.closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K) :
    (D.restrict K hN).U = D.U.subgroupOf K ∧
    (D.restrict K hN).opposite = D.opposite.subgroupOf K ∧
    (∀ g ∈ K, ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u*n*v) := by
  refine ⟨D.restrict_U K hN hx,D.restrict_opposite K hN hx,?_⟩
  intro g hg
  obtain ⟨u,hu,n,hn,v,hv,he⟩ := (D.restrict K hN).cells (D.restrict_laws h K hN hx)
    (D.restrict_generated K hN hx gen) ⟨g,hg⟩
  rw [D.restrict_U K hN hx] at hu hv
  exact ⟨u.val,hu,n.val,hn,v.val,hv,congrArg Subtype.val he⟩

end Abstract

section Height

variable {G : Type} {ι : Type*} [Group G] [Finite ι]
  (D : Datum G ι) [IsMulCommutative D.H]
  {p : ℕ} [Fact p.Prime] (hu : IsPGroup p D.U) (ht : ¬ p ∣ Nat.card D.H)
  (hd : Disjoint D.opposite D.U)
  {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Finite (F i)] (w : RootWeights D.H D.X F)
  (hs : ∀ i (a : (F i)ˣ), ∃ h, w.χ i h = a^2)
  (hq : ∀ i, 4 ≤ Nat.card (F i))
  (hp : ∀ i j : {i // D.pos i}, i ≠ j → ∃ h, w.χ i h = 1 ∧ w.χ j h ≠ 1)
  (hn : ∀ i j : {i // ¬ D.pos i}, i ≠ j → ∃ h, w.χ i h = 1 ∧ w.χ j h ≠ 1)
  (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
  (cv : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Coordinates D.opposite)
  (hc : Nat.card ι ≤ 240)

include hu ht hd hs hq hp hn cu cv hc

theorem all_roots [Finite G] (h : D.ActionLaws)
    (conj : ∃ g, D.U.map (MulAut.conj g).toMonoidHom = D.opposite)
    (cells : ∀ g : G, ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u*n*v)
    (gen : (⨆ i, D.X i) = ⊤) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume G) ∧
      ∀ L : Subgroup (MulAut G ⧸ GI.Simple.inner G), At e L :=
  D.low_of_action h hu ht hd conj w hs hq hp hn cu cv hc cells gen

theorem ambient (h : D.Laws) (K : Subgroup G) [Finite K] (hN : D.N ≤ K)
    (hx : ∀ i, D.X i ≤ K)
    (conj : ∃ g ∈ K, D.U.map (MulAut.conj g).toMonoidHom = D.opposite)
    (gen : Subgroup.closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume K) ∧
      ∀ L : Subgroup (MulAut K ⧸ GI.Simple.inner K), At e L :=
  D.low_subgroup h K hN hx hu ht hd conj w hs hq hp hn cu cv hc gen

end Height

section Split

open GI.Geck RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] (b : P.Base) (K : Type*) [Field K]

theorem split_data {p : ℕ} [Fact p.Prime] [CharP K p] :
    let U := ⨆ i, ⨆ _ : b.IsPos i, (frame b K i).root
    let V := ⨆ i, ⨆ _ : ¬ b.IsPos i, (frame b K i).root
    IsPGroup p U ∧ Disjoint V U ∧ ∃ g ∈ group b K, U.map (MulAut.conj g).toMonoidHom = V :=
  ⟨split_isPGroup b K,split_disjoint b K,split_longest b K⟩

theorem split_cell
    (support : ∀ (i : b.support) (j : ι), b.IsPos j → j ≠ i.val →
      ⁅(frame b K i).root,(frame b K j).root⁆ ≤
        ⨆ k, ⨆ _ : b.IsPos k, ⨆ _ : k ≠ i.val, (frame b K k).root) :
    let U := ⨆ i, ⨆ _ : b.IsPos i, (frame b K i).root
    ∀ g ∈ group b K, ∃ u ∈ U, ∃ n ∈ monomial b K, ∃ v ∈ U, g = u*n*v :=
  split_cells b K support

theorem split_height {ι : Type} {P : RootPairing ι ℤ M N}
    [Fintype ι] [P.IsReduced] {b : P.Base} (s : Coloring b)
    (K : Type) [Field K] [Finite K]
    (support : ∀ (i : b.support) (j : ι), b.IsPos j → j ≠ i.val →
      ⁅(frame b K i).root,(frame b K j).root⁆ ≤
        ⨆ k, ⨆ _ : b.IsPos k, ⨆ _ : k ≠ i.val, (frame b K k).root)
    (c : ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Coordinates
      (⨆ i, ⨆ _ : b.IsPos i, (frame b K i).root))
    (hi : Nat.card ι ≤ 240) (hq : 5 < Nat.card K) :
    let _ := split_group_finite b K
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume (group b K)) ∧
      ∀ L : Subgroup (MulAut (group b K) ⧸ GI.Simple.inner (group b K)), At e L :=
  split_low_of_coordinates s K support c hi hq

end Split

#print axioms bruhat
#print axioms normalizer_and_opposite
#print axioms subgroup
#print axioms all_roots
#print axioms ambient
#print axioms Datum.B_product
#print axioms Datum.U_normalizes_rest
#print axioms Datum.rep_square
#print axioms Datum.reflect_root
#print axioms Datum.cross
#print axioms Datum.cells
#print axioms Datum.double_cosets
#print axioms Datum.normalizer_U
#print axioms Datum.sign_reversing
#print axioms Datum.opposite_coords
#print axioms Datum.unique_opposite
#print axioms Datum.map_opposite
#print axioms Datum.restrict_laws
#print axioms Datum.restrict_generated
#print axioms Datum.restrict_B
#print axioms Datum.restrict_disjoint
#print axioms Datum.restrict_opposite_conj
#print axioms Datum.pair_onto
#print axioms Datum.pair_opposite
#print axioms Datum.low_of_cells
#print axioms Datum.low
#print axioms Datum.low_of_action
#print axioms Datum.low_subgroup

#print axioms split_data
#print axioms split_cell
#print axioms split_height
#print axioms split_action
#print axioms split_longest
#print axioms split_rank_one
#print axioms split_generated
#print axioms split_laws
#print axioms split_cells
#print axioms split_disjoint
#print axioms split_isPGroup
#print axioms split_torus_prime
#print axioms split_low_of_coordinates

end GI.Verification.GeckBruhatAudit
