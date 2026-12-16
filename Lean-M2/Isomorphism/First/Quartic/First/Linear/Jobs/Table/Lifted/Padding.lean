import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Entry
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Padding

/-!
# Physical inputs after padding

The public generator list is extended by identities. The scope
itself keeps its old generators, the associated row permutations
and the restricted cells. This distinction lets the input and
output use the same coordinates through the full traversal.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

open GI.Quartic.TableRAM.Primitive

variable {α : Type} {Γ : Context α} {c : α → PrimitiveCase}

theorem Live.portion (live : Live Γ c) :
    Permit Γ (fun i => (c i).ground.place) (fun i => (c i).task) := by
  have route := (SessionPort.basic live).restrict
    (fun i => (c i).level.outer.used (c i).padded) (by
      intro i w hw
      change w ∈ (c i).solve.requests (c i).x.f
      rw [(c i).log]
      exact hw)
  exact (SessionPort.resize (b := fun i => (c i).level)
    (A := fun i => Answer (c i).aligned.acting) (fun i => (c i).task) route).plain

namespace Known

variable (k : Known Γ c)
include k

theorem ambient : Base Γ (fun i => (c i).ground.x) := by
  have base := (read (x := fun i => (c i).x.session) k.input).1
  exact ⟨k.size,Primitive.Abelian.enlarge (fun i => (c i).x.R)
    (fun i => (c i).x.t) k.size k.measure base.gens⟩

theorem raw_image :
    PermList Γ (fun i => (c i).ground.raw.map (c i).ground.y.x.P.subtype) := by
  apply Word.congr k.action
  intro i
  exact congrArg (Codec.permutation _).list.put (c i).raw_action.symm

theorem ready : Cover.Ready Γ (fun i => (c i).ground) := by
  refine ⟨k.image_data,k.degree.add k.size,k.request,k.cap,?_,
    ⟨k.size,k.home.gens,k.ambient.start⟩,k.raw_image⟩
  dsimp only [PrimitiveCase.ground,PrimitiveCase.source]
  exact k.profile

theorem seen : Cover.Seen Γ (fun i => (c i).initial) :=
  ⟨k.ready,k.arity,k.action,k.restriction⟩

theorem series : Word Γ (fun i => First.Quartic.series (c i).path) := by
  simp only [PrimitiveCase.path,id_eq,PrimitiveCase.ground,PrimitiveCase.source]
  exact k.interval

end Known


end GI.Quartic.TableRAM.Lifted
