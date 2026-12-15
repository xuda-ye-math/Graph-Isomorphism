import Isomorphism.Quartic.Model.Physical
import Isomorphism.Quartic.Model.Projection
import Isomorphism.Quartic.Graph.Lower.Witness

/-!
# Linking a separately priced ordinary projection

A different affine solver can return a different ordered list of
generators. The entire projection, second structural pass and price
are therefore instantiated with that solver. No comparison between
the two encodings of a coset is required.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Alternate

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.RAM.QuarticProjection

variable {m : ℕ} {t : Tables.Rates} {p : Rules} {a : Monomial}
    (S : Large.Solvers p) (e : ℕ)
    (hs : ∀ d hd, (S d hd).Correct) (hp : ∀ d hd, Exact.Priced (S d hd))
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m t)
    (O : ∀ d, 5 ≤ d → OrdinaryProjection d p.index) (ho : ∀ d hd, (O d hd).Correct)
    (ha : ∀ d hd, OrdinaryPriced (O d hd) a)

def projection : Large.Projections p :=
  fun d hd => GI.Quartic.Cyclic.projection (O d hd) (ho d hd) e

def layers (U : OrdinaryResidual (m+1) O) : Layers m (projection (p := p) e O ho) :=
  let W := Wide.program ho (RAM.QuarticProjection.ordinary Listed.listing e U)
  RAM.QuarticProjection.layers (c := p) Listed.listing e
    (Wide.unlisted (RAM.QuarticProjection.Cyclic.program m e) W)

include hs hp hm ha

theorem source (C : Large.Entry.Source m S)
    (B : Large.TopProgram m (projection (p := p) e O ho)) :
    HasWindow (sharedProgram m t X.code C.code B.code) := by
  let P := projection (p := p) e O ho
  let l := GI.Quartic.Cyclic.price e a
  have hP (d : ℕ) (hd : 5 ≤ d) : (P d hd).Correct :=
    GI.Quartic.Cyclic.correct _ (ho d hd) e
  let R := Large.exactServices S e l P
  have cr (d : ℕ) (hd : 5 ≤ d) : (R d hd).Correct :=
    Exact.correct hd _ _ _ _ _ (hs d hd) (hP d hd)
  have pr (d : ℕ) (hd : 5 ≤ d) : (R d hd).Priced :=
    Exact.priced hd _ _ _ _ _ (hp d hd)
      (GI.Quartic.Cyclic.priced hd _ (ho d hd) e (ha d hd))
  let E := Large.exactAlgorithm S e l P hs hP (C.first e l) (C.second e l hP B)
  obtain ⟨hC, full, integer⟩ := Table.prepared_bound t hm X E 0
    (fun d hd => (R d hd).expansion_correct hd (cr d hd))
    (fun d hd => (R d hd).expansion_priced hd (hP d hd) (pr d hd))
  exact ⟨_, _, _, hC, full, integer, polynomial_family full⟩

theorem window (Q : Large.Entry.Replay m S) (U : OrdinaryResidual (m+1) O) :
    HasWindow (layerProgram m t X.code Q.code (layers (p := p) e O ho U).code) := by
  unfold layerProgram
  rw [← top_code (layers (p := p) e O ho U)]
  exact source S e hs hp hm X O ho ha Q.source (top (layers (p := p) e O ho U))

end GI.Quartic.Model.Reduced.Alternate
