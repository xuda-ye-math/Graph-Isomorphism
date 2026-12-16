import GIReduce.Abelian.Preliminary.Direct.Read
import GIReduce.Abelian.Preliminary.Direct.Expanded
import GITheory.Bound.Intersection.ComputedLifts

/-!
# The matching input from a clipped chart

For each coordinate, compute its restricted kernel by deterministic
paired sifting. The resulting Boolean relation is used twice, first to
identify a class and then to clip the matching generators to it. No
enumeration of the kernel or of a quotient group is required.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful GI.Service Subgroup

variable {H G Q I P : Type*} [Group H] [Group G] [Group Q] [Group P]
    {K : I → Type} [∀ i, Group (K i)] [DecidableEq I] [DecidableEq P]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (θ : H →* Q) (hθ : θ = π.comp q)
    (clip : (I → Bool) → H → H) (hc : Clips q π e clip)
    (E : ∀ i, Subgroup (K i)) [(product π e E).Normal]
    (f : H →* P) (hf : Presents q f (joint π e E))
    (r : Request H) (L : Lifts θ r.left)
    {a b : ℕ} (D : Domain H (Fin a)) (V : Domain P (Fin b))

def classes : I → I → Bool :=
  let s := kernelInput θ r L
  let ρ := read q π e θ hθ clip hc E f hf
  let U := D.restrict θ.ker
  detects s ρ (fun i => Lifts.compute U.ρ.toPerm V.ρ.toPerm U.faithful V.faithful (ρ i) s)

theorem classes_correct [∀ i, (E i).Normal] :
    Identifies π e (r.left.map q) E (classes q π e θ hθ clip hc E f hf r L D V) :=
  identifies _ _ _ π e (r.left.map q) E _ (kernelInput_image q π θ hθ r L)
    (reads q π e θ hθ clip hc E f hf)

variable (rows : List I)

def assembled :=
  let b := classes q π e θ hθ clip hc E f hf r L D V
  matchingInput r θ L rows (fun i => clip (b i)) f

theorem assembled_length :
    (assembled q π e θ hθ clip hc E f hf r L D V rows).generators.length =
      r.first.length + rows.length * L.kernel.length :=
  matching_length _ _ _ _ _ _

variable [Finite I] [∀ i, (E i).Normal] [∀ i, Finite (K i)]

theorem assembled_correct (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))
    (hq : Function.Surjective q) (hr : ∀ i, i ∈ rows) :
    (assembled q π e θ hθ clip hc E f hf r L D V rows).solutions =
      f '' (q ⁻¹' (expansion π e (r.left.map q) E m h : Set G)) :=
  matching_exact q π e r θ L rows _ _ f E m h
    (cuts π e q r θ L hθ clip hc _) hθ
    (classes_correct q π e θ hθ clip hc E f hf r L D V) hf hq hr

end GI.Abelian.Preliminary.Direct
