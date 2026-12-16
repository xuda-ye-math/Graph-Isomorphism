import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cases
import Isomorphism.Quartic.Model.Reduced.Scripts

/-!
# Installing a common homogeneous player

The auxiliary packet kind has only one vector tag. Inspection of the
semantic address shows that exactly the three preceding cases can
appear with that tag. The same live homogeneous player therefore
supplies the vector part of the installed controller.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Serves

variable {a : Invocation U} {ok : Regular.Layers.Source → Prop} (h : Serves a ok)

include h

theorem dispatch (z : a.X.Job) (hz : a.reached z) (live : Visible.live z)
    (tag : (packetAt z).kind = .vector) :
    Visible.Displays a.P a.f z (a.auxStep z) ok := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|y)|(y|y)
  · let L : First a.R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare i s r => exact h.compare L i s r path hz live
    | probe i => exact h.probe L i path hz
    | preliminary => cases tag
  · cases tag
  · exact h.recursive y hz
  cases tag

end Serves

end GI.Quartic.Large.Linear.Jobs.VectorRAM


namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs

variable (main : GI.CFSG.Factors)

theorem vector_of_service {ok : Regular.Layers.Source → Prop} (play : Visible.Plays ok)
    (service : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)),
      VectorRAM.Serves a ok) : ScriptFor main .vector :=
  ⟨ok,play,fun d hd a => (service d hd a).dispatch⟩

end GI.Quartic.Model.Reduced.Installed

