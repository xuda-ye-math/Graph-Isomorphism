import GIReduce.Bound.Enumeration.Ordinary.Cells
import GIReduce.Bound.Enumeration.Ordinary.Model
import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Model
import Isomorphism.First.Quartic.Ordinary.LayerAffine.Interface

/-! # Uniform affine solver and the model tariff -/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Components

open GI.Faithful.Ordinary.Frame GI.Quartic.OrdinaryRAM.Regular
open GI.Faithful.Ordinary.Frame.Enumeration.Model (core plan)

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)

abbrev affine : Layers.Affine.Solver k := fun _ hd => (core base k main hd).affine

theorem priced : Layers.Affine.Priced (affine base k main) (plan base k).b :=
  fun _ hd => (core base k main hd).bounded

end GI.Quartic.OrdinaryRAM.Components
