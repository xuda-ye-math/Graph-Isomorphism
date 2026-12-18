import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Physical

/-!
# Linking any uniformly priced exact solver at the two physical entries

Both passes use the same frame code. The graph traversal can be
chosen independently of the structural call rates.
-/

noncomputable section

namespace GI.Quartic.Model.Budgeted

open GI.Faithful.Ordinary GI.RAM.QuarticProjection

variable {m : ℕ} {t : Tables.Rates} {p : Rules}
    (S : Large.Solvers p) (e : ℕ) (main : GI.CFSG.Factors)
    (hs : ∀ d hd, (S d hd).Correct) (hp : ∀ d hd, Exact.Priced (S d hd))
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m t)

include hs hp hm

theorem source_window (C : Large.Entry.Source m S)
    (B : Large.TopProgram m (c := p) (fun d _ => Exact.projection main d p.index e)) :
    HasWindow (sharedProgram m t X.code C.code B.code) := by
  let P : Large.Projections p := fun d _ => Exact.projection main d p.index e
  let l := Exact.layers p.index e
  have hP : ∀ d hd, (P d hd).Correct := fun d _ => Exact.projection_correct main d p.index e
  let R := Large.exactServices S e l P
  have cr (d : ℕ) (hd : 5 ≤ d) : (R d hd).Correct :=
    Exact.correct hd _ _ _ _ _ (hs d hd) (hP d hd)
  have pr (d : ℕ) (hd : 5 ≤ d) : (R d hd).Priced :=
    Exact.priced hd _ _ _ _ _ (hp d hd) (Exact.projection_priced main hd p.index e)
  let E := Large.exactAlgorithm S e l P hs hP (C.first e l) (C.second e l hP B)
  obtain ⟨hC, full, integer⟩ := Table.prepared_bound t hm X E 0
    (fun d hd => (R d hd).expansion_correct hd (cr d hd))
    (fun d hd => (R d hd).expansion_priced hd (hP d hd) (pr d hd))
  exact ⟨_, _, _, hC, full, integer, polynomial_family full⟩

theorem entry_window (Q : Large.Entry.Replay m S)
    (L : Layers m (c := p) (fun d _ => Exact.projection main d p.index e)) :
    HasWindow (layerProgram m t X.code Q.code L.code) := by
  unfold layerProgram
  rw [← top_code L]
  exact source_window S e main hs hp hm X Q.source (top L)

end GI.Quartic.Model.Budgeted
