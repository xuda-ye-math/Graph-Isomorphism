import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Vector.Homogeneous.Quartic.Split.Reach

/-!
# The realized preliminary gate

On a sound transcript the split actually visits the synchronized
preliminary child with a complete denominator list and the full table.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

theorem split_delivers (inc : (vectors R t e).Inclusion X)
    (aux : (fullAttachments R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (S : Split.System A.linear A.top.ker I)
    (many : 2 ≤ Fintype.card I) (primitive : S.τ.Primitive) (base : I)
    (edge : Mixed.Edge d (Mixed.factor d e) A.profile (A.attachmentFull S base))
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (fee calls : ℕ) (f : R.ShortAnswers t.rules) :
    let B := Mixed.family R e X
    let action := splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound
      S many primitive base edge probe fee calls
    ValidShort f action.body →
    (∀ q ∈ action.visits f, ValidShort f (go q) → B.Good (B.next z q) ((go q).run f)) →
    ∃ a : FullAttachment R t e, a.gate ∧
      ∃ h : Label.Step a.profile.label (B.label z), (fullAttachPort aux z a h).child ∈ action.visits f := by
  intro B action hf hv
  let child : Child R t e := ⟨p,P,u,w,v,N,A,hn,hr,path,localMass,y⟩
  let task (r : A.Relations S base) (a : I → I → N.Clipped) : FullAttachment R t e :=
    ⟨child,I,many,S,primitive,base,path.extend edge,a,r.generators,r.short⟩
  have hs (r : A.Relations S base) (a : I → I → N.Clipped) :
      Label.Step (task r a).profile.label ((Mixed.family R e X).label z) := by
    rw [hl]
    exact edge.step
  let row := cellFragment inc models est A S hn path localMass z go hl y many
  let last := fun r a => fullAttachPort aux z (task r a) (hs r a)
  let r := probe.body.run f
  let T := Script.series A S base y go row last r
  let cells := (Script.collect N (Script.pairs A S base)).run (T.answer f)
  have h := Script.assemble_delivers A S base y go row last probe many hl hm
    (fun s a => fullAttachKind aux z (task s a) (hs s a)) fee calls finish sound f hf hv
  exact ⟨task r cells,⟨h.1,h.2.1⟩,hs _ _,h.2.2⟩

end GI.Faithful.Ordinary.Frame.Quartic
