import GIReduce.Auxiliary.SingleExponential.SmallTable.Meet
import GIReduce.Table.Quartic.Ordinary
import GIReduce.Table.Label.InducedPrice
import GIReduce.Table.Fixed.Direct

/-!
# Rows over a group given on few letters

Each faithful letter is a block of its own, so every local group is
trivial. Extra copies of the letters make the listed branch available
without changing the kernel. The policy width is zero and the split
allowance depends on the number of letters alone. Every question of
the resulting program is an intersection of two cosets of the group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.SmallTable

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Label GI.Tables.Fixed.Quartic

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

/-- The faithful right action on the letters. -/
abbrev letterAction : RightAction G (Fin s) := RightAction.ofPerm R.action

theorem letterAction_kernel : (letterAction R).toPerm.ker = ⊥ := by
  rw [show (letterAction R).toPerm = R.action from RightAction.toPerm_ofPerm R.action]
  exact (MonoidHom.ker_eq_bot_iff R.action).mpr R.injective

/-- Each letter is the only point of its block. -/
def unitLayer : Layer (letterAction R) (letterAction R) where
  parent := id
  covers := Function.surjective_id
  respects _ _ := rfl

theorem unitLayer_order (j : Fin s) :
    Nat.card ((unitLayer R).children j).action.toPerm.range ≤ 1 := by
  refine ((unitLayer R).order_by j (fun _ => ()) ?_).trans_eq Nat.card_unique
  intro g h _ x hx
  have e : x = j := hx
  subst e
  exact (show (letterAction R).act x g.val = x from g.property).trans
    (show (letterAction R).act x h.val = x from h.property).symm

/-- The letters, repeated once more than the class parameter. -/
abbrev copyPoints : RightAction G (Fin ((d + 1) * s)) := Copies.points (letterAction R) d

/-- All copies of a letter lie over that letter. -/
abbrev copyLayer : Layer (copyPoints R) (letterAction R) := Copies.layer (unitLayer R) d

theorem copyLayer_order (j : Fin s) :
    Nat.card ((copyLayer R).children j).action.toPerm.range ≤ 2 ^ 0 :=
  (Copies.order (unitLayer R) d j).trans (unitLayer_order R j)

theorem copyLayer_listed : ListedLayer (copyLayer R) d :=
  Copies.listed (unitLayer R) d le_rfl
    (fun j => (unitLayer_order R j).trans Nat.one_le_two_pow)

/-- The listed branch with trivial local groups. -/
abbrev rowMode : Policy (copyLayer R) 0 := .listed (copyLayer_order R)

theorem copyPoints_kernel {k : ℕ} (τ : RightAction G (Fin k)) :
    (copyPoints R).toPerm.ker ≤ τ.toPerm.ker := by
  have h : (copyPoints R).toPerm.ker = ⊥ :=
    (Copies.kernel (letterAction R) d).trans (letterAction_kernel R)
  rw [h]
  exact bot_le

theorem copyPoints_pos (hs : 1 ≤ s) : 1 ≤ (d + 1) * s :=
  Nat.mul_pos (Nat.succ_pos d) hs

variable (t : Tables.Input G)

/-- The cells with compressed generator lists. -/
def shrunk : Cells G t.rows := fun i j => shrink R (t.cell i j)

theorem shrunk_entries : entries (shrunk R t) = entries t.cell := by
  funext i j
  exact shrink_exact R (t.cell i j)

theorem shrunk_small : SmallCells s (shrunk R t) :=
  fun i j => shrink_compact R (t.cell i j)

variable (r : Rates)

/-- Every question is answered by the local intersection. -/
def localReplies : Replies R r t := fun q => reply R q.val

theorem localReplies_valid {α : Type} (p : Cmd R r t α) : Valid (localReplies R t r) p :=
  fun q _ => reply_good R q.val

variable (hd : 1 ≤ d) (hs : 1 ≤ s)

/-- One transitive problem for each row, followed by their conjunction. -/
def rowProgram : Cmd R r t (Answer G) :=
  Label.Orbit.solve (Scope.self R) r t hd t.action (copyPoints_pos hs) (rowMode R)
    (copyPoints_kernel R t.action) (shrunk R t)

theorem rowProgram_pairs : OnlyPairs (rowProgram R t r hd hs) :=
  OnlyPairs.induced (Scope.self R) r t hd t.action (copyPoints_pos hs) (copyLayer_listed R)
    (copyLayer_order R) (copyPoints_kernel R t.action) (shrunk R t)

/-- The answer with the questions solved locally. -/
def rowAnswer : Answer G := (rowProgram R t r hd hs).run (localReplies R t r)

theorem rowAnswer_good : t.Good s (rowAnswer R t r hd hs) := by
  have h := Label.Orbit.solve_exact (Scope.self R) r t hd t.action (copyPoints_pos hs)
    (rowMode R) (copyPoints_kernel R t.action) (shrunk R t) (localReplies R t r)
    (by rw [shrunk_entries]; exact t.compatible) (localReplies_valid R t r _)
  rw [shrunk_entries] at h
  exact And.intro h (Label.Orbit.solve_compact (Scope.self R) r t hd t.action
    (copyPoints_pos hs) (rowMode R) (copyPoints_kernel R t.action) (shrunk R t)
    (localReplies R t r))

theorem rowProgram_within {W : ℕ}
    (hw : Label.Orbit.basis (Scope.self R) r t ((d + 1) * s) t.rows * allowance s 0 ≤ W) :
    Query.Within (fun q => q.val.measure R) (localReplies R t r) (rowProgram R t r hd hs)
      ⟨W ^ 46, W ^ 43, W ^ 26⟩ :=
  Label.Orbit.solve_within (Scope.self R) r t hd t.action (copyPoints_pos hs) (rowMode R)
    (copyPoints_kernel R t.action) (shrunk R t) (localReplies R t r) hw (shrunk_small R t)

end GI.Auxiliary.SingleExponential.SmallTable
