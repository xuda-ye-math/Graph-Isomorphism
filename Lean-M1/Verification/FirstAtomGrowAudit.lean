import GIMachine.First.Atom.Grow.Dense
import GIMachine.First.Atom.Grow.Flags
import GIMachine.First.Atom.Probe.Pair

/-!
# Checking the generator lift and dense recovery

The derived iteration is already stationary when it would first reach
the trivial subgroup. The recovered generator word gives the prescribed
minimal normal subgroup in the original degree. Its machine reads four
registers and preserves the arbitrary suffix in the output register.
-/

noncomputable section

namespace GI.Verification.FirstAtomGrow

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Atom GI.Service
open GI.Faithful (Perm)

theorem visible_pair (v : View) (s : List v.G) (x y : v.X) (hs : listGroup s = ⊤) :
    ((v.D.pairReps s x y).map v.act).length ≤ v.n ^ 2 ∧
    ∀ g : v.G, ∃ t ∈ (v.D.pairReps s x y).map v.act,
      v.act g * t⁻¹ ∈ listGroup ((v.D.pairList s x y).map v.act) := by
  constructor
  · rw [List.length_map, ← v.size]
    exact v.D.pairReps_length s x y
  intro g
  obtain ⟨r,hr,he⟩ := v.D.pairReps_cover s x y hs g
  refine ⟨v.act r,List.mem_map_of_mem hr,?_⟩
  rw [listGroup_map, v.D.pairList_eq s x y hs, ← map_inv, ← map_mul,
    Subgroup.mem_map_iff_mem v.faithful]
  exact he

theorem stationary {b : ℕ} (s l : List (Perm b)) (i j : ℕ)
    (h : Service.trivial (Grow.bracket s ((Grow.step s)^[i] l))) :
    Grow.descent s l (i + j) = Grow.descent s l i := by
  rw [Grow.descent, Grow.descent, Nat.add_comm, Function.iterate_add_apply,
    Grow.step_fixed s _ h]

theorem compressed_bound (v : View) (A : Piece v.G (Fintype.card v.X)) :
    ((Codec.permutation v.n).list.put (A.gens.map v.act)).length ≤ Image.capacity v.n := by
  have h : (A.gens.map v.act).length ≤ v.n * v.n := by
    rw [List.length_map, ← pow_two, ← v.size]
    exact A.length
  apply ((Codec.permutation v.n).list_length_le _ ((v.n+1)*(v.n+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  rw [← pow_two]
  exact Tables.Size.permutation le_rfl g

theorem witness_nonidentity (v : View) (s : List v.G) (x : v.X)
    {m : ℕ} (A : Piece (v.D.ρ.stabilizer x) m) :
    1 ∉ Grow.witness v s x A := by
  let E := v.D.restrict (v.D.ρ.stabilizer x)
  intro h
  obtain ⟨g,hg,hw⟩ := List.mem_flatMap.mp h
  have ho := E.outside_some (v.D.stab (v.D.grow s A) x) A.gens
    (Option.mem_toList.mp hg)
  obtain ⟨y,hy,hp⟩ := List.mem_map.mp hw
  obtain ⟨⟨l,z⟩,hz,rfl⟩ := List.mem_map.mp hy
  have e : z = 1 := by
    apply Subtype.ext
    exact (map_eq_one_iff v.act v.faithful).mp hp
  have hc := E.centralize_iff A.gens g z
  rw [Option.mem_toList.mp hz] at hc
  have ht := (hc.mp (mem_rightSet_self (listGroup l) z)).1
  rw [e, one_mul, inv_mem_iff] at ht
  exact ho.2 ht

theorem image_group (v : View) [Nontrivial v.G] (s : List v.G) (x : v.X)
    {m : ℕ} (A : Piece (v.D.ρ.stabilizer x) m) (hs : listGroup s = ⊤)
    (hp : v.D.ρ.Primitive) (hd : Dense v.D.ρ)
    {N : Subgroup v.G} [N.Normal] (h : MinimalNormal N) :
    listGroup ((v.D.densePiece s x A hs hp hd).gens.map v.act) = N.map v.act := by
  change listGroup ((v.D.reduce (v.D.recover s x A)).map v.act) = _
  rw [listGroup_map, v.D.reduce_eq, v.D.recover_eq s x A hs hp hd h]

variable {α : Type} (v : α → View) (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X)
    {m : α → ℕ} (A : ∀ a, Piece ((v a).D.ρ.stabilizer (x a)) (m a))

def ports : Context α where
  Key := Fin 4
  val i a := if i = 0 then ones (v a).n
    else if i = 1 then (Codec.permutation (v a).n).list.put ((s a).map (v a).act)
    else if i = 2 then ones ((v a).e (x a)).val
    else (Codec.permutation (v a).n).list.put
      ((A a).gens.map ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype))

theorem machine [∀ a, Nontrivial (v a).G] (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive) (hd : ∀ a, Dense (v a).D.ρ) :
    ∃ (p : Program) (c d : ℕ), ∀ (r : State) (a : α) (n : ℕ),
      (∀ i : Fin 4, r.reg i.val = (ports v s x A).val i a) →
      (∀ i : Fin 4, ((ports v s x A).val i a).length ≤ n) →
      (∀ j, 5 ≤ j → r.reg j = []) →
      RunsTo p r (r.set 4 ((Codec.permutation (v a).n).list.put
        (((v a).D.densePiece (s a) (x a) (A a) (hs a) (hp a) (hd a)).gens.map (v a).act)
          ++ r.reg 4)) (c * (n+1)^d) := by
  let Γ := ports v s x A
  have hn : Num Γ (fun a => (v a).n) := Word.input Γ (0 : Fin 4)
  have hl : Image.PermList Γ (fun a => (s a).map (v a).act) := Word.input Γ (1 : Fin 4)
  have hx : Num Γ (fun a => ((v a).e (x a)).val) := Word.input Γ (2 : Fin 4)
  have ha : Image.PermList Γ (fun a => (A a).gens.map
      ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype)) := Word.input Γ (3 : Fin 4)
  exact Word.compile (Grow.densePiece v s hs x A hp hd hn hl hx ha) (fun i => i.val) 4 5
    (fun i => Nat.lt_succ_of_lt i.isLt) (by decide) (fun i => i.isLt.ne)

/-- Quantify over every abstract domain in one theorem. To instantiate
the formula compiler, choose one represented job for each pair of input
and output words. The program receives only its four ordinary inputs. -/
structure Request where
  w : View
  [nt : Nontrivial w.G]
  generators : List w.G
  point : w.X
  degree : ℕ
  part : Piece (w.D.ρ.stabilizer point) degree
  spans : listGroup generators = ⊤
  primitive : w.D.ρ.Primitive
  dense : Dense w.D.ρ

attribute [instance] Request.nt

def input (j : Request) : Fin 4 → Bits :=
  fun i => (ports (fun _ : Unit => j.w) (fun _ => j.generators)
    (fun _ => j.point) (m := fun _ => j.degree) (fun _ => j.part)).val i ()

def output (j : Request) : Bits :=
  (Codec.permutation j.w.n).list.put ((j.w.D.densePiece j.generators j.point j.part
    j.spans j.primitive j.dense).gens.map j.w.act)

def boundary (j : Request) := (input j, output j)

def sample (b : Set.range boundary) : Request := Classical.choose b.property

theorem uniform :
    ∃ (p : Program) (c d : ℕ), ∀ (r : State) (j : Request) (n : ℕ),
      (∀ i, r.reg i.val = input j i) →
      (∀ i, (input j i).length ≤ n) →
      (∀ k, 5 ≤ k → r.reg k = []) →
      RunsTo p r (r.set 4 (output j ++ r.reg 4)) (c * (n+1)^d) := by
  obtain ⟨p,c,d,h⟩ := machine (fun b => (sample b).w) (fun b => (sample b).generators)
    (fun b => (sample b).point) (m := fun b => (sample b).degree)
    (fun b => (sample b).part) (fun b => (sample b).spans)
    (fun b => (sample b).primitive) (fun b => (sample b).dense)
  refine ⟨p,c,d,?_⟩
  intro r j n hr hn hf
  let b : Set.range boundary := ⟨boundary j, j, rfl⟩
  have he : boundary (sample b) = boundary j := Classical.choose_spec b.property
  have hi : input (sample b) = input j := congrArg Prod.fst he
  have ho : output (sample b) = output j := congrArg Prod.snd he
  rw [← ho]
  refine h r b n (fun i => (hr i).trans (congrFun hi i).symm) ?_ hf
  intro i
  change (input (sample b) i).length ≤ n
  rw [hi]
  exact hn i

#print axioms Probe.pairList
#print axioms Probe.pairReps
#print axioms visible_pair
#print axioms Grow.reduce_map
#print axioms Grow.trivial_map
#print axioms Grow.commutators_map
#print axioms Grow.bracket_map
#print axioms Grow.abelian_map
#print axioms Grow.grow_map
#print axioms Grow.bracket_word
#print axioms Grow.isTrivial
#print axioms Grow.test
#print axioms Grow.step_word
#print axioms Grow.stages_word
#print axioms Grow.step_fixed
#print axioms Grow.stages_bound
#print axioms Grow.descend_map
#print axioms Grow.descent_word
#print axioms Grow.elevate_map
#print axioms Grow.elevate
#print axioms Grow.minimal
#print axioms Grow.outside
#print axioms Grow.witness_length
#print axioms Grow.stab_map
#print axioms Grow.recover_map
#print axioms Grow.grow
#print axioms Grow.recover
#print axioms Grow.witness_word
#print axioms Grow.densePiece
#print axioms Grow.trivial
#print axioms Grow.first
#print axioms Grow.other
#print axioms Grow.equal
#print axioms Grow.block
#print axioms Grow.negate
#print axioms stationary
#print axioms compressed_bound
#print axioms witness_nonidentity
#print axioms image_group
#print axioms machine
#print axioms uniform

end GI.Verification.FirstAtomGrow
