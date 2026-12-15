import GIReduce.Abelian.Letters.Search
import GITheory.Abelian.Letters.Support

/-!
# Computing the short support

The scan accepts evaluated block operators. Its correctness certificate
identifies them with the commutator lifts. Thus the running operator
and actual scan count can be retained directly.
-/

namespace GI.Abelian.Letters

open Module

variable {I H F V : Type*} [Fintype I] [DecidableEq I] [Group H] [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V] {m : I → ℕ}

def extract {n : ℕ} (T : Template n) (L : Lift H (Alt m) (End F V))
    (hm : ∀ i, 6 ≤ m i) (hn : (n : F) ≠ 0)
    [DecidableEq (End F V)] (B : Blocks (Positions (sizes m)) (End F V))
    (hb : B = (T.system m).blocks L) (xs : List (Positions (sizes m))) (hx : ∀ i, i ∈ xs) :
    Support L × ℕ :=
  let p := B.search xs
  have h := B.search_spec xs hx
  have hs : ((T.system m).blocks L).Maximal p.kept := hb ▸ h.1
  have he : p.value = T.picked m p.kept L := h.2.1.trans (congrArg (fun D => Blocks.op D p.kept) hb)
  (⟨reserve m p.kept,(T.support L p.kept hm hn hs).size,
    (T.support L p.kept hm hn hs).labels,p.value,by rw [he]; exact hs.nonzero,
    by rw [he]; exact T.point_lifts m p.kept L hs⟩,p.visits)

theorem extract_visits {n : ℕ} (T : Template n) (L : Lift H (Alt m) (End F V))
    (hm : ∀ i, 6 ≤ m i) (hn : (n : F) ≠ 0)
    [DecidableEq (End F V)] (B : Blocks (Positions (sizes m)) (End F V))
    (hb : B = (T.system m).blocks L) (xs : List (Positions (sizes m))) (hx : ∀ i, i ∈ xs) :
    (extract T L hm hn B hb xs hx).2 ≤ xs.length := (B.search_spec xs hx).2.2

noncomputable def shortSupport (L : Lift H (Alt m) (End F V)) (hm : ∀ i, 6 ≤ m i) :
    Support L := by
  classical
  exact (extract (template F) L hm (order_nonzero F) _ rfl Finset.univ.toList
    (fun i => Finset.mem_toList.mpr (Finset.mem_univ i))).1

end GI.Abelian.Letters
