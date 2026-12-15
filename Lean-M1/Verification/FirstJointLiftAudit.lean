import GIMachine.First.Joint.Lift.Ambient
import GIMachine.First.Joint.Lift.Generators
import GIMachine.First.Joint.Lift.Map
import GIMachine.First.Joint.Lift.Program
import GIMachine.First.Joint.Lift.Return

/-!
# The matrix of full preimages and the first block of a joint reply

Check the input layout, a halting execution, decoding of every returned
matrix, its individual solution sets and the generator counts. A second
execution projects the final reply with its original order and repetitions.
-/

namespace GI.Verification.FirstJointLift

open GI.RAM GI.Tables GI.Faithful
open GI.RAM.First.Joint.Lift

theorem execution :
    ∃ (Q : ℕ → Program) (A e : ℕ), ∀ (r : ℕ) {H P : Type} [Group H] [Group P]
      {d s b k : ℕ} (D : Fixed.Projection d s b H P) (c : Cells P k) (u : State),
      (∀ i, 30+r ≤ i → u.reg i = []) →
      let input := Codec.nat.put s ++ (Codec.nat.put b ++ (Codec.nat.put k ++
        ((Packet.columnCodec s b).list.put (D.base.gens.map
          (D.base.action.prod (D.target.comp D.project))) ++
          (Packet.matrixCodec b k).put (fun i j => (c i j).map (GeneratorCoset.project D.target)))))
      let m := fun i j => (D.cells c i j).map (GeneratorCoset.project D.base.action)
      let result := (Packet.matrixCodec s k).put m
      ∃ t, Halts ⟨[Q r],u.set 0 input⟩ t (u.set 0 result) ∧ t ≤ A*(input.length+1)^e ∧
        (Packet.matrixCodec s k).decode result = some m ∧
        ∀ i j, entries m i j = D.base.action '' (D.project ⁻¹' entries c i j) ∧
          ∀ z, m i j = some z → z.generators.length ≤ s^2 := by
  obtain ⟨Q,A,e,run⟩ := program
  refine ⟨Q,A,e,?_⟩
  intro r H P gH gP d s b k D c u hu
  obtain ⟨t,exec,le⟩ := run r D c u hu
  refine ⟨t,exec.halts,le,Codec.decode_put _ _,?_⟩
  intro i j
  constructor
  · exact (projected_solutions D.base.action (D.cells c i j)).trans
      (congrArg (Set.image D.base.action) (D.pull_exact (c i j)))
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact (List.length_map _).le.trans (D.compact c i j w hw)

theorem response :
    ∃ (Q : ℕ → Program) (A e : ℕ), ∀ (r : ℕ) {p n : ℕ}
      (q : Answer (Perm p × Perm n)) (u : State), (∀ i, 30+r ≤ i → u.reg i = []) →
      let input := Codec.nat.put p ++ (Codec.nat.put n ++ (Payload.cosetCodec (p+n)).option.put
        (q.map (GeneratorCoset.project (First.Lift.block p n))))
      let z := q.map (GeneratorCoset.project (MonoidHom.fst _ _))
      let result := Codec.nat.put p ++ (Payload.cosetCodec p).option.put z
      ∃ t, Halts ⟨[Q r],u.set 0 input⟩ t (u.set 0 result) ∧ t ≤ A*(input.length+2)^e ∧
        (GeneratorCoset.interpret z).solutions = Prod.fst '' (GeneratorCoset.interpret q).solutions
          ∧ ∀ w, q = some w → z = some ⟨w.generators.map Prod.fst,w.rep.1⟩ := by
  obtain ⟨Q,A,e,run⟩ := Return.program
  refine ⟨Q,A,e,?_⟩
  intro r p n q u hu
  obtain ⟨t,exec,le⟩ := run r q u hu
  refine ⟨t,exec.halts,le,projected_solutions (MonoidHom.fst _ _) q,?_⟩
  intro w h
  subst q
  rfl

theorem ambient_formula {α : Type} {Γ : Formula.Context α} {d p : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (R : ∀ a, Numbered (d a) (p a) (G a))
    (Z : ∀ a, LocalBase (d a)) (hp : Formula.Num Γ p) (hn : Formula.Num Γ (fun a => (Z a).degree))
    (hl : First.Image.PermList Γ (fun a => (R a).gens.map (R a).action))
    (hk : First.Image.PermList Γ (fun a => (Z a).gens.map (Z a).group.subtype)) :
    Formula.Word Γ (fun a => (Codec.permutation (p a + (Z a).degree)).list.put
      ((addAuxiliary (R a) (Z a)).gens.map (addAuxiliary (R a) (Z a)).action)) :=
  Formula.Word.congr (ambient_word hp hn hl hk)
    (fun a => congrArg (Codec.permutation _).list.put (ambient_eq (R a) (Z a)))

#print axioms ambient_eq
#print axioms ambient_word
#print axioms ambient_formula
#print axioms cell_eq
#print axioms unwrap_word
#print axioms read_word
#print axioms coset_word
#print axioms cell_word
#print axioms matrix_eq
#print axioms matrix_word
#print axioms Data.word
#print axioms program
#print axioms map_word
#print axioms first_word
#print axioms generators_word
#print axioms Return.project_word
#print axioms Return.program
#print axioms execution
#print axioms response

end GI.Verification.FirstJointLift
