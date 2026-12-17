import GIReduce.Algebra.Finite.Cost.Transition.Effective
import GIReduce.Position.Batches.Mixed.Effective
import GIReduce.Algebra.Finite.Cost.Power.Linear

/-!
# Auditing solvable transport

The first statement unpacks the ordinary service in terms of the
original field, generators and action. The examples run the actual
selector and service on a two-dimensional unipotent module in
characteristic two. They include a unique shift, an invariant line
with full stabilizer, and an empty transporter.
-/

namespace GI.Verification.SolvableAudit

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport
open GI.Position.Batches.Mixed Module

universe u
variable {F : Type*} {H P : Type} {V : Type u} [Field F] [Finite F] [Group H]
    [AddCommGroup V] [Module F V] [Fintype P] [DecidableEq H] [DecidableEq P]
    {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin e) (ZMod p) F)
    (q : LinearQuestion F H V P)

theorem service :
    let r := ((Operations.ofFieldBasis P d).linear q).answer
    let n := e * q.dimension
    (∀ g, g ∈ answers r ↔
      (Submodule.span F {v | v ∈ q.source}).map (q.action.act g) =
        Submodule.span F {v | v ∈ q.target}) ∧
    (∀ c, r = some c → c.generators.length ≤ (Fintype.card P)^2) ∧
    q.leaves (Coordinates.readBasis d) ≤ (n+1)^30 * ((n^2+1)^30+1) := by
  intro r n
  refine ⟨fun g => ?_,fun c hc => ?_,q.basis_bound d⟩
  · exact Set.ext_iff.mp (q.effective_exact (Coordinates.readBasis d)) g
  · rw [pow_two,← Nat.card_eq_fintype_card]
    exact q.effective_short (Coordinates.readBasis d) hc

theorem counts :
    let r := q.profile (Coordinates.readBasis d)
    let n := e * q.dimension
    let height := 4*n + 4*n^2 + 4
    let leaves := (n+1)^30 * ((n^2+1)^30+1)
    r.depth ≤ height ∧ r.visits ≤ leaves*height ∧
    r.charge ≤ leaves*height*((Fintype.card P)^2+1)^2 := by
  simpa only [Cost.height,Cost.leaves,Cost.stageRate,add_assoc] using q.profile_basis d

theorem chargedRows :
    let n := e*q.dimension
    q.rowUnits d ≤ (n+1)^30*((n^2+1)^30+1) * (4*n + (4*n^2+2) + 2) *
      Cost.localLimit p (Cost.reserve P n q.points.length q.generators.length
        (q.source.length*e) (q.target.length*e) (4*n + (4*n^2+2) + 2)) :=
  q.rowUnits_bound d

theorem chargedServices :
    let n := e*q.dimension
    q.serviceUnits d ≤ (n+1)^30*((n^2+1)^30+1) * (4*n + (4*n^2+2) + 2) *
      Cost.serviceLimit p (Cost.reserve P n q.points.length q.generators.length
        (q.source.length*e) (q.target.length*e) (4*n + (4*n^2+2) + 2)) :=
  q.serviceUnits_bound d

theorem chargedCombined :
    let n := e*q.dimension
    q.combinedUnits d ≤ (n+1)^30*((n^2+1)^30+1) * (4*n + (4*n^2+2) + 2) *
      Cost.combinedLimit p (Cost.reserve P n q.points.length q.generators.length
        (q.source.length*e) (q.target.length*e) (4*n + (4*n^2+2) + 2)) :=
  q.combinedUnits_bound d

section Example

abbrev K := ZMod 2
abbrev G := Multiplicative K
def pi : RightAction G K where
  act x g := x + g.toAdd
  act_one _ := add_zero _
  act_mul x g h := (add_assoc x g.toAdd h.toAdd).symm
def allG : List G := [Multiplicative.ofAdd 1]
theorem gen : listGroup allG = ⊤ := by
  apply top_unique
  intro g _
  have hg : g.toAdd = 0 ∨ g.toAdd = 1 := by
    have : ∀ x : K, x=0 ∨ x=1 := by decide
    exact this _
  rcases hg with h|h
  · rw [show g = 1 from congrArg Multiplicative.ofAdd h]
    exact Subgroup.one_mem _
  · rw [show g = Multiplicative.ofAdd 1 from congrArg Multiplicative.ofAdd h]
    exact Subgroup.subset_closure List.mem_cons_self

def Kcoords : Coordinates K K where
  gens := [1]
  tests := [LinearMap.id]
  spans := by
    apply top_unique
    intro x _
    simpa using (rowSpan K [(1:K)]).smul_mem x (row_mem List.mem_cons_self)
  separates x h := h _ List.mem_cons_self

def trivial : LinearRight K G K where
  act _ := LinearMap.id
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem cocycle : trivial.Cocycle Multiplicative.toAdd := fun _ _ => rfl

def base : Frame 2 K where
  G := G
  V := K
  π := pi
  faithful := by
    intro g h he
    have h' := Equiv.Perm.congr_fun (congrArg Inv.inv he) 0
    rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at h'
    exact Multiplicative.toAdd.injective (by simpa [pi] using h')
  points := [0,1]
  full := by decide
  gens := allG
  generated := gen
  action := trivial
  solvable := trivial.from_source
  coords := Kcoords


def column (v : K × K) (i : Fin 2) := if i = 0 then v.1 else v.2

def vector (v : K × K) : Fin 2 →₀ K :=
  ⟨Finset.univ.filter (fun i => column v i ≠ 0),column v,fun i => by simp⟩

def basis : Basis (Fin 2) K (K × K) := Basis.ofRepr {
  toFun := vector
  invFun x := (x 0,x 1)
  map_add' x y := by
    ext i
    change column (x+y) i = column x i + column y i
    by_cases h : i = 0 <;> simp [column,h]
  map_smul' c x := by
    ext i
    change column (c • x) i = c • column x i
    by_cases h : i = 0 <;> simp [column,h]
  left_inv x := by
    change (column x 0,column x 1) = x
    simp [column]
  right_inv x := by
    ext i
    change column (x 0,x 1) i = x i
    fin_cases i <;> simp [column] }

def question (x y : K × K) : LinearQuestion K G (K × K) K where
  solvable := inferInstance
  generators := allG
  generated := gen
  faithful := pi
  injective := base.faithful
  points := [0,1]
  complete := by decide
  dimension := 2
  basis := basis
  action := trivial.homogenize Multiplicative.toAdd cocycle
  source := [x]
  target := [y]

def test (x y : K × K) : Option (ℕ × List ℕ) :=
  (((Operations.effective K Kcoords).linear (question x y)).answer).map fun c =>
    (c.rep.toAdd.val,c.generators.map fun g => g.toAdd.val)

def shift : Affine base := ⟨Multiplicative.toAdd,cocycle,(1 : K)⟩

#guard ((shift.solve (Dispatch.effective 2 K)).answer.map fun c =>
  (show G from c.rep).toAdd.val) == some 1
#guard test (0,1) (1,1) == some (1,[])
#guard test (1,0) (1,0) == some (0,[1])
#guard test (1,0) (0,1) == none

def testCounts (x y : K × K) :=
  let r := (question x y).profile Kcoords
  (r.depth,r.visits,r.charge)

#guard testCounts (0,1) (1,1) == (7,16,20)
#guard testCounts (1,0) (1,0) == (5,9,11)
#guard testCounts (1,0) (0,1) == (4,4,5)
#guard (let r := Cost.affineProfile shift; (r.depth,r.visits,r.charge)) == (3,3,3)

def testUnits (x y : K × K) :=
  Cost.units ((question x y).task Kcoords (Coordinates.readBasis basis))

#guard Cost.affineUnits shift == 259
#guard testUnits (1,0) (0,1) == 2147

def mulTest : Option (GeneratorCoset G) × ℕ :=
  let t := ScalarProgram.complete [0,(1:K)] allG (ScalarProgram.program 2
    [(Multiplicative.ofAdd (1:K),Multiplicative.ofAdd (1:K))] (Multiplicative.ofAdd 1))
  let σ := ScalarProgram.bothService pi (H := G)
  (t.run σ,(t.requests σ).length)

def addTest : Option (GeneratorCoset G) × ℕ :=
  let t := AdditiveProgram.additive 1 2 [0,(1:K)] allG (1:K)
  let σ := AdditiveProgram.bothService Kcoords pi Multiplicative.toAdd
  (t.run σ,(t.requests σ).length)

#guard (mulTest.1.map fun c => (c.rep.toAdd.val,c.generators.length),mulTest.2) == (some (1,0),104)
#guard (addTest.1.map fun c => (c.rep.toAdd.val,c.generators.length),addTest.2) == (some (1,0),689)
#guard Cost.affineServiceUnits shift == 2482

#guard Cost.affineCombinedUnits shift == 3472
#guard Cost.combined ((question (1,0) (0,1)).task Kcoords (Coordinates.readBasis basis)) == 6462

def rep := trivial.homogenize Multiplicative.toAdd cocycle

def actionTest : (Fin 2 → K) × ℕ :=
  let ps := ActionProgram.input basis rep allG
  let t := ActionProgram.applyForward [0,(1:K)] ps
    (ActionProgram.valid basis rep pi base.faithful allG) (Multiplicative.ofAdd 1)
    (fun i => if i = 0 then 0 else 1)
  let σ := ActionProgram.both pi K
  (t.run σ,(t.requests σ).length)

def drift (g : G) : K × K := (g.toAdd,0)

theorem drift_cocycle : rep.Cocycle drift := by
  intro g h
  change (g.toAdd+h.toAdd,(0:K)) = ((g.toAdd + (0:K) • h.toAdd) + h.toAdd,0+0)
  rw [zero_smul,add_zero,add_zero]

def affineTest : (Fin 2 → K) × ℕ :=
  let ps := ActionProgram.affineInput basis rep drift allG
  let t := ActionProgram.applyAffine [0,(1:K)] ps
    (ActionProgram.validAffine basis rep drift drift_cocycle pi base.faithful allG)
    (Multiplicative.ofAdd 1) (fun _ => 0)
  let σ := ActionProgram.both pi K
  (t.run σ,(t.requests σ).length)

#guard (actionTest.1 0,actionTest.1 1,actionTest.2) == ((1:K),1,1055)
#guard (affineTest.1 0,affineTest.1 1,affineTest.2) == ((1:K),0,3193)

def childTest : ((K × K) × (K × K)) × ℕ :=
  let ps := ActionProgram.input basis rep allG
  let t := Cost.Transition.childRows [0,(1:K)] ps
    (ActionProgram.valid basis rep pi base.faithful allG) allG (Multiplicative.ofAdd 1)
    [column (0,1),column (1,0)]
  let σ := ActionProgram.both pi K
  let r := (t.run σ).2
  (((r[0]! 0,r[0]! 1),(r[1]! 0,r[1]! 1)),(t.requests σ).length)

def childDrift : (K × K) × ℕ :=
  let ps := ActionProgram.affineInput basis rep drift allG
  let t := Cost.Transition.childAffine [0,(1:K)] ps
    (ActionProgram.validAffine basis rep drift drift_cocycle pi base.faithful allG) allG
    (Multiplicative.ofAdd 1) (column (0,0))
  let σ := ActionProgram.both pi K
  let r := (t.run σ).2
  ((r 0,r 1),(t.requests σ).length)

#guard childTest == ((((1:K),1),(1,0)),3158)
#guard childDrift == (((1:K),0),6369)

end Example

section Nonsolvable

/- A nonsolvable permutation cover with nontrivial solvable image.
The shift along the fixed line is a cocycle. Its transporter is
the whole nonidentity fiber of the second projection. -/

abbrev Sym := Equiv.Perm (Fin 5)
abbrev CoverG := Sym × G
abbrev CoverP := Fin 5 ⊕ K

def hiddenPerm : RightAction CoverG CoverP :=
  Paired.action (RightAction.ofPerm (MonoidHom.id Sym)) pi

theorem hiddenFaithful : Function.Injective hiddenPerm.toPerm := by
  intro g h e
  have ha (x : CoverP) := Equiv.Perm.congr_fun (congrArg Inv.inv e) x
  simp only [RightAction.inv_toPerm_apply] at ha
  refine Prod.ext ?_ (pi.eq_of_act_eq base.faithful fun x => Sum.inr.inj (ha (.inr x)))
  apply inv_injective
  exact Equiv.Perm.ext fun i => Sum.inl.inj (ha (.inl i))

def coverAction := rep.comap (MonoidHom.snd Sym G)

noncomputable def hidden : Frame 2 CoverP where
  G := CoverG
  V := K × K
  π := hiddenPerm
  faithful := hiddenFaithful
  points := Finset.univ.toList
  full _ := by simp
  gens := Finset.univ.toList
  generated := top_unique fun g _ => Subgroup.subset_closure (by simp)
  action := coverAction
  coords := Coordinates.readBasis basis
  solvable := solvable_range_via rep.left (MonoidHom.snd Sym G) _ rep.from_source fun _ h => h

noncomputable def hiddenShift : Affine hidden where
  f g := ((g : CoverG).2.toAdd,0)
  target := ((1:K),0)
  cocycle g h := by
    change ((g : CoverG).2.toAdd + (h : CoverG).2.toAdd,(0:K)) =
      (((g : CoverG).2.toAdd + (0:K) • (h : CoverG).2.toAdd) + (h : CoverG).2.toAdd,0+0)
    rw [zero_smul,add_zero,add_zero]

theorem hidden_correct :
    ¬ Group.IsSolvable CoverG ∧
    (∃ g, coverAction.act g (0,1) ≠ (0,1)) ∧
    answers (hiddenShift.solve (Dispatch.effective 2 CoverP)).answer =
      {g : CoverG | g.2.toAdd = 1} := by
  refine ⟨fun hs => Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := MonoidHom.fst Sym G) fun g => ⟨(g,1),rfl⟩),
    ⟨(1,Multiplicative.ofAdd (1:K)),?_⟩,?_⟩
  · intro he
    have hh : (0:K) + 1 • (1:K) = 0 := congrArg Prod.fst he
    simp at hh
  · rw [(hiddenShift.solve _).correct]
    ext g
    change ((g : CoverG).2.toAdd,(0:K)) = (1,0) ↔ (g : CoverG).2.toAdd = 1
    simp

end Nonsolvable

#print axioms ActionProgram.applyForward_power
#print axioms ActionProgram.displacement_power
#print axioms Cost.Transition.childRows_spec
#print axioms Cost.Transition.childAffine_spec
#print axioms Cost.Transition.affine_bound
#print axioms LinearQuestion.expandedUnits_power
#print axioms hidden_correct
#print axioms Frame.residual_killed
#print axioms Frame.Stage.quotient_solvable
#print axioms service
#print axioms counts
#print axioms chargedRows
#print axioms chargedServices
#print axioms chargedCombined
#print axioms Cost.affineCombined_power
#print axioms LinearQuestion.combinedUnits_power_raw
#print axioms Cost.Partition.relation_iff
#print axioms Cost.Selector.chief_spec
#print axioms Cost.Assembly.together_spec
#print axioms AdditiveProgram.additive_correct
#print axioms ScalarProgram.powered_spec
#print axioms PermutationProgram.derived_spec
#print axioms Dispatch.effective
#print axioms Frame.search_visits
#print axioms LinearQuestion.effective
#print axioms Operations.effective
#print axioms test

end GI.Verification.SolvableAudit

