import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Path

/-!
# The unique exposed question of an issued row request

On the actual path the translation test always succeeds. Compression
does not alter the answer numbering, so the response wire passes
through unchanged.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

namespace Channel

variable (x : Channel)

variable (q : x.Request) (active : x.inner.session.used x.inner.plan q)

abbrev Single := q.val.problem.q ≤ x.d ∧ q.val.extra.degree = 0

include active in
theorem single : x.Single q := by
  obtain ⟨hk,a,b,e⟩ := x.ordinary _ q active
  unfold Single
  rw [e]
  exact ⟨(by decide : 1 ≤ 5).trans x.hd,rfl⟩

abbrev uncompressed := Translate.single (n := x.n) (r := Row.publicRates 0 x.d)
  q.val (x.single q active)

abbrev visible := x.sent (x.uncompressed q active)

theorem expand_eq :
    x.expand q = .ask (x.uncompressed q active) .done := by
  unfold expand Translate.convert
  rw [dite_eq_left (x.single q active)]

theorem exposed : x.reached (x.visible q active) := by
  rw [reached,x.path_eq,x.path_inner]
  refine List.mem_map_of_mem (f := x.sent) (List.mem_flatMap.mpr ⟨q,active,?_⟩)
  rw [x.expand_eq q active]
  exact List.mem_cons_self

theorem script_eq :
    x.inner.script q = x.script (x.visible q active) := by
  change ((x.expand q).requests x.service).flatMap (fun w => x.script (x.sent w)) = _
  rw [x.expand_eq q active]
  exact List.append_nil _

theorem response_eq :
    x.inner.session.response q = x.response (x.visible q active) := by
  change q.val.problem.response (addAuxiliary x.R q.val.extra)
    ((x.expand q).run x.service) = _
  rw [x.expand_eq q active]
  rfl

theorem question_eq :
    x.question (x.visible q active) =
      (Ordinary.Table.request x.R (Compress.question x.R q.val)).encode := rfl

end Channel

end GI.Quartic.TableRAM.Lifted

