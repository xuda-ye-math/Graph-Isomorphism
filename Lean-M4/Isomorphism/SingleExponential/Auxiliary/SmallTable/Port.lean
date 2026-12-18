import Isomorphism.SingleExponential.Auxiliary.SmallTable.Meet
import Isomorphism.SingleExponential.Auxiliary.SmallTable.Rows
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Plain

/-!
# The local port of the small table service

Every request of the row program is one wreath pair over the letters
with no auxiliary factor. Its degree is one more than the number of
letters, so twice the visible budget bounds the traversal. The reply
is computed without an external call and the script stays empty.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Problem

variable (q : Problem)

/-- The session whose replies are the local intersections. -/
abbrev session : Session := ⟨q.s, q.s, q.G, q.numbered, q.t, rates, q.replies, fun _ => []⟩

end Problem

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem}

theorem Visible.route (V : Visible Γ q) (hs : ∀ a, 0 < (q a).s) :
    SessionPort.Route Γ (fun a => (q a).session)
      (fun a => (q a).session.used ((q a).rowProgram (hs a))) := by
  refine ⟨V.degree, fun a w _ =>
    GI.Auxiliary.SingleExponential.SmallTable.reply_good (q a).numbered w.val, ?_⟩
  intro β Δ e inc w live data
  have pair := fun i => (GI.Auxiliary.SingleExponential.SmallTable.rowProgram_pairs
    (q (e i)).numbered (q (e i)).t Problem.rates (hs (e i)) (hs (e i))).ordinary _ _ (live i)
  have size : Num Δ (fun i => (q (e i)).s) := V.degree.weaken inc
  have hb : Num Δ (fun i => 2 * 2 ^ (q (e i)).s) := (Num.const Δ 2).mul (V.budget.weaken inc)
  have cap : ∀ i, 2 ^ ((w i).val.problem.q + (w i).val.problem.q *
      ((q (e i)).s + (w i).val.extra.degree)) ≤ 2 * 2 ^ (q (e i)).s := fun i => by
    have h0 : (w i).val.extra.degree = 0 := congrArg LocalBase.degree (pair i).2
    have h1 : (w i).val.problem.q + (w i).val.problem.q *
        ((q (e i)).s + (w i).val.extra.degree) = (q (e i)).s + 1 := by
      rw [(pair i).1, h0]
      omega
    exact le_of_eq (by rw [h1, pow_succ'])
  exact Plays.done ((meet_word
    (fun i => (w i).val.problem.group (addAuxiliary (q (e i)).numbered (w i).val.extra))
    (data.count.add (data.count.mul (size.add data.degree))) ⟨_, hb, cap⟩ _ _
    data.left data.right).congr fun i => rfl)

theorem Visible.port (V : Visible Γ q) (hs : ∀ a, 0 < (q a).s) :
    SessionPort.Plain Γ (fun a => (q a).session)
      (fun a => (q a).session.used ((q a).rowProgram (hs a))) :=
  (V.route hs).plain

end GI.RAM.Auxiliary.SingleExponential.SmallTable
