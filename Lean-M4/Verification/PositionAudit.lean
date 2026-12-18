import GITheory.Position.Series

/-!
# Independent audit of marking and charging

The statement below exposes the actual subgroup of the upper endpoint,
the common set of disjoint marks and the quotient map at each mark.
The series bound is tested on every composition chain, using the orders
of the actual node images. A two-level example checks that detection
at an ancestor suppresses both descendants.
-/

noncomputable section

namespace GI.Verification.PositionAudit

open GI.Position

variable {S X ι : Type*} [Group S] [Fintype X] [Fintype ι] [Finite S]
  {D : Slots S X} (F : Forest D ι)

theorem marking [DecidableEq X] {B : Subgroup S} {T : Type*} [Group T] [IsSimpleGroup T]
    (hna : ¬ IsMulCommutative T) (p : B →* T) (hp : Function.Surjective p)
    (t : ℕ) (hk : D.kernel t ≤ p.ker.map B.subtype) :
    ∃ (J : Subgroup B) (I : Finset ι), J.Normal ∧ Group.IsPerfect J ∧
      Function.Surjective (p.comp J.subtype) ∧
      (I : Set ι).PairwiseDisjoint F.region ∧
      D.support (J.map B.subtype) ⊆ I.biUnion F.region ∧
      t ≤ ∑ i ∈ I, min t (F.region i).card ∧
      ∀ i ∈ I,
        let O := F.obs i
        (O.image (p.ker.map B.subtype)).relIndex (O.image B) = Nat.card T ∧
        ∃ h : J ≤ O.C.subgroupOf B,
          let q := (O.restrict B).comp (Subgroup.inclusion h)
          ∃ f : q.range →* T, Function.Surjective f ∧
            (∀ x : J, f (q.rangeRestrict x) = p x.val) ∧
            f.ker = (p.comp J.subtype).ker.map q.rangeRestrict := by
  have := Simple.perfect_of_nonabelian hna
  obtain ⟨L⟩ := exists_lift hp
  refine ⟨L.J, F.marks (L.J.map B.subtype), L.normal, L.perfect, L.surjective,
    F.disjoint _, F.cover _, F.weight L hk, ?_⟩
  intro i hi
  let O := F.obs i
  obtain ⟨h, ha⟩ := O.restriction L (F.read_mark L hi)
  refine ⟨?_, h, L.quotient _ ha⟩
  have hindex := observed_index (L.local_onto h) (L.local_kernel h (O.restrict B) ha)
  change ((p.ker.subgroupOf (O.C.subgroupOf B)).map (O.restrict B)).relIndex
    (O.restrict B).range = _ at hindex
  rwa [O.restrict_map, O.restrict_range] at hindex

theorem every_chain (t : ℕ) (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ^ t ≤ ∏ i, Nat.card (F.obs i).act.range ^ min t (F.region i).card := by
  simpa only [Observation.size, Observation.image, Subgroup.top_subgroupOf, Subgroup.map_top]
    using F.basic_bound t c

section Nested

variable (S : Type*) [Group S] [Finite S]

def slots : Slots S Bool where
  idle _ := ⊥
  translate _ := 1
  carry g h _ hh := by simp [Subgroup.mem_bot.mp hh]

def node (visible : Bool) : Observation S where
  C := ⊤
  Q := S
  group := inferInstance
  finite := inferInstance
  act := if visible then (⊤ : Subgroup S).subtype else 1

theorem visible_silent : (node S true).silent = ⊥ := by
  ext g
  rw [Observation.mem_silent _ (show g ∈ (node S true).C from Subgroup.mem_top _),
    Subgroup.mem_bot]
  rfl

theorem hidden_silent : (node S false).silent = ⊤ := by
  apply top_unique
  intro g _
  exact (Observation.mem_silent _ (show g ∈ (node S false).C from Subgroup.mem_top _)).mpr rfl

def region : Option Bool → Finset Bool
  | none => Finset.univ
  | some b => {b}

def nested (visible : Bool) : Forest (slots S) (Option Bool) where
  region := region
  obs i := node S (i.isSome || visible)
  nested := by decide
  parent _ := Or.inl rfl
  leaf x := ⟨some x, Finset.mem_singleton_self _,
    (show (node S true).silent ≤ ⊥ from (visible_silent S).le)⟩

theorem above (i j : Option Bool) :
    region i ⊂ region j ↔ i.isSome = true ∧ j = none := by
  revert i j
  decide

variable {S}

theorem root_marks (K : Subgroup S) (hne : K ≠ ⊥) :
    (nested S true).marks K = {none} := by
  ext i
  rw [Forest.mem_marks, Forest.maximal]
  have h : ¬ K ≤ ⊥ := fun hh => hne (bot_unique hh)
  cases i <;> simp [nested, visible_silent, above, h]

theorem leaf_marks (K : Subgroup S) (hne : K ≠ ⊥) :
    (nested S false).marks K = {some false, some true} := by
  ext i
  rw [Forest.mem_marks, Forest.maximal]
  have h : ¬ K ≤ ⊥ := fun hh => hne (bot_unique hh)
  cases i with
  | none => simp [nested, hidden_silent]
  | some b =>
    cases b <;> simp [nested, visible_silent, hidden_silent, above, h]

theorem no_marks (showRoot : Bool) : (nested S showRoot).marks ⊥ = ∅ := by
  ext i
  simp [Forest.maximal]

end Nested

end GI.Verification.PositionAudit

#print axioms GI.Verification.PositionAudit.marking
#print axioms GI.Verification.PositionAudit.every_chain
#print axioms GI.Verification.PositionAudit.root_marks
#print axioms GI.Verification.PositionAudit.leaf_marks
