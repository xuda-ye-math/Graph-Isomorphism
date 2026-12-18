import GIReduce.Auxiliary.SingleExponential.Input
import GIReduce.Algebra.Finite.CyclicUnit

/-!
# Both correcting units at a given letter permutation

The first unit transports two cyclic spaces. The second transports
their specified generators. The two independent basis lists remain
in the original algebras even for actions with a nontrivial kernel.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.PairInput

open GI.Position.Batches GI.FiniteAlgebra Module MulOpposite

variable {F V A B : Type*} {G X : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
  [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
  (q : PairInput F G X V A B)

theorem moved_space (x : V) (g : G) (a : Aˣ) :
    (rowSpan F (cyclicRows q.c x)).map (q.P.D.move g a).toLinearMap =
      rowSpan F (cyclicRows q.c (q.P.D.move g a x)) := by
  ext y
  rw [Submodule.mem_map,cyclicRows_correct,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ((cyclicRows_correct _ _ _).mp hv)
    exact ⟨b,(q.P.move_commutes x g a b.unop).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b • x,(cyclicRows_correct _ _ _).mpr (Submodule.mem_span_singleton.mpr ⟨b,rfl⟩),
      q.P.move_commutes x g a b.unop⟩

theorem cyclic (y : V) (g : G) :
    q.P.D.aligns (rowSpan F (cyclicRows q.c q.source)) (rowSpan F (cyclicRows q.c y)) g ↔
      g ∈ q.P.solutions q.source y := by
  change (∃ a : Aˣ, _) ↔ ∃ (a : Aˣ) (b : Bˣ), q.P.move g a b q.source = y
  refine exists_congr fun a => ?_
  rw [moved_space,cyclicRows_iff]
  exact exists_congr fun b => by rw [Pair.move_apply]

variable [DecidableEq F] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (e : Basis (Fin k) (ZMod p) F) (y : V) (g : G)

def first := q.P.D.correction e q.a q.b (cyclicRows q.c q.source) (cyclicRows q.c y) g

theorem first_iff : (q.first e y g).isSome ↔ g ∈ q.P.solutions q.source y :=
  (q.P.D.correction_iff ..).trans (q.cyclic y g)

def second (a : Aˣ) :=
  cyclicUnit e q.c (Coordinates.fromBasis q.b) (q.P.D.move g a q.source) y

theorem second_passes {a : Aˣ} (ha : q.first e y g = some a) : (q.second e y g a).isSome := by
  have he := q.P.D.correction_some e q.a q.b _ _ _ ha
  rw [moved_space] at he
  exact (cyclicUnit_iff ..).mpr he

def specified := (q.first e y g).bind fun a => (q.second e y g a).map (Prod.mk a)

theorem specified_some {t : Aˣ × Bˣ} (h : q.specified e y g = some t) :
    q.P.move g t.1 t.2 q.source = y := by
  obtain ⟨a,_,ha⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  have he := cyclicUnit_correct e q.c (Coordinates.fromBasis q.b) (q.P.D.move g a q.source) y
  unfold second at hb
  rw [hb] at he
  rw [Pair.move_apply]
  exact he

theorem specified_iff : (q.specified e y g).isSome ↔ g ∈ q.P.solutions q.source y := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t.1,t.2,q.specified_some e y g ht⟩
  · intro h
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((q.first_iff e y g).mpr h)
    rw [specified,ha,Option.bind_some,Option.isSome_map]
    exact q.second_passes e y g ha

def allLabels :=
  (q.specified e q.target 1).isSome &&
    q.gens.all fun t => (q.specified e q.source t).isSome

theorem allLabels_iff : q.allLabels e ↔ q.solutions = Set.univ := by
  rw [allLabels,Bool.and_eq_true,List.all_eq_true,solutions,q.P.full_iff _ _ q.gens q.top]
  simp only [specified_iff]

theorem test_size :
    (TwoCopies.tests (Context.coeffAction F A V) (Coordinates.fromBasis q.b)
      (q.P.D.movedRows (cyclicRows q.c q.source) g) (cyclicRows q.c y)).length =
       2*(q.l + q.l)*q.n ∧
    finrank F (TwoCopies.pairAlgebra (Context.coeffAction F A V)
      (q.P.D.movedRows (cyclicRows q.c q.source) g) (cyclicRows q.c y)) ≤ 4*q.m := by
  simpa only [cyclicRows_length] using q.P.D.correction_size q.a q.b
    (cyclicRows q.c q.source) (cyclicRows q.c y) g

end GI.Auxiliary.SingleExponential.PairInput
