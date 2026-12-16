import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Channel

/-!
# The occurrence map from uncompressed rows to projected calls

Each request is translated in place and then compressed in the same
presentation. The exact projected oracle is enough for validity of
the inner table because all its issued pairs are safe.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

namespace Channel

variable (x : Channel)

theorem ordinary : OnlyPairs x.inner.plan :=
  Row.program_ordinary (Row.service (Row.seed 0) x.hd) x.R x.t x.hd
    (Nat.le_add_right _ _) x.hg x.hv

theorem safe : Safe x.μ x.inner.plan :=
  Row.program_safe (Row.service (Row.seed 0) x.hd) x.R x.t x.hd
    (Nat.le_add_right _ _) x.hg x.hv

theorem path_eq : x.path = (x.translated.requests x.service).map x.sent := by
  erw [path,x.body,Relabel.requests,Compress.requests,List.map_map]
  rfl

theorem projected (h : x.sound) (w : x.Ask) (hw : w ∈ x.translated.requests x.service) :
    Projected x.s x.μ w.val (x.service w) := by
  have active : x.reached (x.sent w) := by
    rw [reached,x.path_eq]
    exact List.mem_map_of_mem (f := x.sent) hw
  exact (Compress.projected_iff (μ := x.μ) x.R w.val (x.service w)).mp (h _ active)

theorem valid (h : x.sound) : x.inner.session.valid x.inner.plan :=
  Translate.exact x.inner.plan x.service ((by decide : 1 ≤ 5).trans x.hd)
    x.ordinary x.safe (x.projected h)

theorem path_inner :
    x.translated.requests x.service =
      (x.inner.plan.requests x.inner.f).flatMap (fun q => (x.expand q).requests x.service) :=
  Query.requests_substitute _ _ _

theorem log_eq : x.log = x.inner.session.visible x.inner.plan := by
  rw [log,x.path_eq,x.path_inner,List.flatMap_map,List.flatMap_assoc]

theorem answer_eq : x.answer = x.inner.session.result x.inner.plan := by
  erw [answer,x.body,Relabel.result,Compress.apply,Query.run_substitute]
  change GI.RAM.ShortRead.Pullback.reply x.R.action (x.translated.run x.service) = _
  erw [translated,Translate.apply,Query.run_substitute]

end Channel

end GI.Quartic.TableRAM.Lifted

