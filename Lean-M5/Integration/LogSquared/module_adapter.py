"""Translate the ordinary-import sources into a single Lean module DAG.

Only the legacy modules pass through this adapter. The theorem interfaces
and the upstream provider are already modules. All generated sources are
retained for inspection and elaborated by the ordinary Lean kernel.
"""
from pathlib import Path
import re

# Ordinary imports previously made these transitive imports available.
extra = {
    "GITheory.Group.Linear.Family.Cost": "Mathlib.LinearAlgebra.FreeModule.Finite.Matrix",
    "GITheory.Group.Linear.Degree": "Mathlib.LinearAlgebra.FreeModule.Finite.Matrix",
    "GITheory.Group.Simple.Alternating.Support.Packing": "Mathlib.Data.Fintype.Lattice",
    "GITheory.Graph.Components": "Mathlib.SetTheory.Cardinal.NatCard",
    "GITheory.Group.Splitting.Stabilizer": "Mathlib.Algebra.Group.Pointwise.Set.Card",
    "GITheory.Group.Services.Search.Measure": "Mathlib.Data.Fintype.Lattice",
}
# Each helper occurs in an exposed definition of its own file.
expose = {
    "GIReduce.Algebra.Finite.Cost.Main": ("theorem relaxed",),
    "GIReduce.Algebra.Finite.Cost.Bounds.Main": ("theorem relaxed",),
    "GITheory.Group.LinearRoot.RankTwo": ("theorem e :",),
    "GITheory.Group.LinearRoot.Index": ("theorem e :",),
    "GIReduce.Graph.Controller.Numbering": ("def changeLabels", "def onPositions"),
    "GIReduce.Graph.Controller.Reply": ("def recover", "theorem onto"),
}
imports = re.compile(r"^(?:public )?import (?:all )?([\w.]+).*?$", re.M)

publics = {
    "Isomorphism.LogSquared.PerfectRAM.Quotient":{"presentation":"presentation"},
    "Isomorphism.LogSquared.CoordinateRAM.TrialBasis":{"extendPrime":"extendPrime"},
    "Isomorphism.SingleExponential.Projection.Installed":{"rate":"rate"},
    "Isomorphism.SingleExponential.Projection.Synchronization":{"atLeast32":"atLeast32"},
    "GIReduce.LogSquared.Positions.TreeDualRootPanel":{"finiteBasis":"finiteBasis"},
    "Isomorphism.SingleExponential.Ordinary.Entry.Machine":{"operations":"operations","registers":"registers"},
    "GIReduce.LogSquared.Coordinates.BlockImage":{"sumEq":"sumEq"},
    "Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Project":{"presentation":"presentation"},
    "Isomorphism.Quartic.Model.Reduced.Visible":{"transferRun":"transferRun"},
    "GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.Single":{"balance":"balance","one_third":"one_third"},
    "GIReduce.LogSquared.Positions.TreePassiveRoundOrigin":{"finiteVectors":"finiteVectors"},
    "GIReduce.Bound.Enumeration.Ordinary.Top.Service":{"makeRules":"makeRules"},
    "GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Service":{"makeRules":"makeRules"},
    "Isomorphism.SingleExponential.Auxiliary.Linearization.Ground":{"algebraAt":"algebraAt"},
    "GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.NativeData":{"both":"both"},
    "Isomorphism.LogSquared.LightRAM.Capacity":{"bundle":"bundle","join":"join","line":"line"},
    "Isomorphism.SingleExponential.Auxiliary.Linearization.Layer":{"totalModule":"totalModule"},
    "Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Bounds":{"bundle":"bundle","join":"join","line":"line"},
    "Isomorphism.SingleExponential.Auxiliary.Double.History":{"decode":"decode"},
    "GIReduce.LogSquared.Positions.PrefixRoute":{"cosetEq":"cosetEq"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Reorder":{"transportAnswer":"transportAnswer"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Marked":{"bigAt":"bigAt","lineAt":"lineAt","lineAt_eq":"lineAt_eq","onSpace":"onSpace"},
    "GIReduce.LogSquared.Coordinates.AtlasNode":{"rightScalars":"rightScalars"},
    "GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.CenterFiber":{"centerMove":"centerMove"},
    "Isomorphism.SingleExponential.Tables.Volumes":{"fee":"fee"},
    "GIReduce.LogSquared.Coordinates.PlaneSchedule":{"Build":"Build","advance":"advance","step":"step","continueAt":"continueAt"},
    "GIReduce.Auxiliary.SingleExponential.Components.Subfields.Orbit":{"rawDeckDemand":"rawDeckDemand","rawDeckDemand_centerClosure_ne_top":"rawDeckDemand_centerClosure_ne_top","deck_equivariance":"deck_equivariance","deck_normal":"deck_normal"},
    "GIMachine.Auxiliary.SingleExponential.Operators.Paths.Plane":{"rowEndMatrixEquiv":"rowEndMatrixEquiv","unitEquivFin1":"unitEquivFin1"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Orbit":{"pull":"pull"},
    "GIReduce.Bound.LogSquared.OrbitCell.Frame":{"withGens":"withGens"},
    "GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Evaluate":{"joined":"joined"},
    "GITheory.Auxiliary.SingleExponential.Operators.Paths.Cell":{"leftUnit":"leftUnit","left_mul_mem":"left_mul_mem","rightUnit":"rightUnit","right_mul_mem":"right_mul_mem"},
    "GIReduce.Auxiliary.SingleExponential.Operators.Paths.PairTest":{"sigma_cast'":"sigma_cast'"},
    "GIReduce.Auxiliary.SingleExponential.Components.Subfields.Tests":{"exists_failing_nat":"exists_failing_nat","exists_unequal_nat":"exists_unequal_nat"},
    "GITheory.Auxiliary.SingleExponential.Components.Subfields.Derived":{"inv":"inv","inv_mul_left":"inv_mul_left","mem_S_inv_of_fix":"mem_S_inv_of_fix","mem_S_mul_of_fix":"mem_S_mul_of_fix","mul":"mul","mul_assoc'":"mul_assoc'","mul_one'":"mul_one'","one":"one","one_mul'":"one_mul'"},
    "GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Scan":{"exists_failOffset":"exists_failOffset"},
    "GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Single":{"balance":"balance","one_third":"one_third"},
    "GIReduce.Vector.Homogeneous.Quartic.Split.Fragment":{"postprocess":"postprocess"},
    "GIReduce.Vector.Homogeneous.Quartic.Split.Ledger":{"sum_zero":"sum_zero"},
    "GIReduce.Abelian.Types.Ordinary.Quartic.History":{"emptyReply":"emptyReply"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Laws":{"at_target":"at_target"},
    "GIReduce.Bound.LogSquared.Marks.Bound":{"rankedFiber":"rankedFiber"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Selection.Roster":{"ambientDec":"ambientDec"},
    "GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Pack":{"assemble":"assemble","rate_eq":"rate_eq"},
    "GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.State":{"exists_depth_nat":"exists_depth_nat"},
    "GITheory.Auxiliary.SingleExponential.Components.Subfields.Pairs":{"rawPairDemand":"rawPairDemand","rawPairDemand_centerClosure_ne_top":"rawPairDemand_centerClosure_ne_top"},
    "GITheory.Auxiliary.SingleExponential.Operators.Paths.Equalizer":{"sigma_cast":"sigma_cast"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Decompose.ChangeSystem":{"change_commute":"change_commute","change_full":"change_full","change_normal":"change_normal"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Chief.SlotList":{"in_range":"in_range"},
    "GITheory.Group.Height.Outer.Geck.Torus.Permutation":{"maps":"maps"},
    "GITheory.Group.Height.Outer.PSU.RankAction.Plane":{"linear":"linear","frame":"frame"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Node":{"rightScalars":"rightScalars"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Stabilizer":{"onFactor":"onFactor"},
    "GITheory.Auxiliary.SingleExponential.Operators.Paths.Edge":{"exists_identification":"exists_identification"},
    "Isomorphism.Enumeration.Upper.Interpreter":{"listed_bound":"listed_bound"},
    "Isomorphism.SingleExponential.Projection.Walk.Select":{"power":"power"},
    "Isomorphism.First.Enumeration.Projection.Inflation.Walk.Select":{"enumerationPower":"enumerationPower"},
    "GITheory.Auxiliary.SingleExponential.Operators.Corner":{"restrictCorner":"restrictCorner"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Native":{"native_step":"native_step"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Decompose.ChangeMap":{"change_exists":"change_exists"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Chief.Scalars":{"identify":"identify"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Descent":{"cut_normal":"cut_normal","cutGroup":"cutGroup","cut_proper":"cut_proper"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Factors":{"transported_ker":"transported_ker","transported_onto":"transported_onto","transported":"transported"},
    "GIReduce.Bound.Height.Meeting.Embed":{"induce":"induce"},
    "GITheory.Group.Height.Outer.Geck.Torus.Semilinear":{"parameter":"parameter","on_root":"on_root"},
    "GITheory.Group.Height.Outer.PSL2.Diagonal":{"ij":"ij"},
    "GITheory.Group.Height.Outer.PSU.RankAction.Projective":{"quotient":"quotient","kernel":"kernel"},
    "GITheory.Auxiliary.SingleExponential.Linearization.Range":{"algebraRing":"algebraRing"},
    "Isomorphism.Enumeration.Lower.Assembly":{"raw_columns":"raw_columns"},
    "GITheory.Auxiliary.SingleExponential.Components.Corner":{"cutComm":"cutComm","cutFixed":"cutFixed","cutMul":"cutMul","products":"products","products_apply":"products_apply","total":"total"},
    "GIReduce.Auxiliary.SingleExponential.Forest.Relay":{"map_proper":"map_proper"},
    "Isomorphism.First.Quartic.Projection.Inflation.Walk.Select":{"power":"power"},
    "Isomorphism.First.Quartic.Ordinary.Startup.Program":{"exists_block":"exists_block"},
    "GIReduce.Auxiliary.SingleExponential.Components.Nonfull":{"strict":"strict"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Fill":{"changeIn":"changeIn"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Stationary":{"changeTarget":"changeTarget"},
    "GIReduce.Bound.Ordinary.Nonprincipal.Realize.Frame":{"withGens":"withGens"},
    "GITheory.Group.Height.Alignment.Independent":{"five":"five"},
    "GITheory.Group.Height.Outer.PSL2.Pair":{"inverse_mem":"inverse_mem","coordinate":"coordinate"},
    "GITheory.Auxiliary.SingleExponential.Components.Subfields.Span":{"centerSpan_mul_mem":"centerSpan_mul_mem"},
    "GITheory.Auxiliary.SingleExponential.Linearization.Matrices":{"rowRing":"rowRing"},
    "GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree.Bundle":{"hasInverse":"hasInverse","assoc":"assoc","right_one":"right_one"},
    "GIReduce.Auxiliary.SingleExponential.Components.Ideals.Conjugate":{"add_inverse":"add_inverse","matched":"matched","matched'":"matched'"},
    "GITheory.Auxiliary.SingleExponential.Components.Multipliers":{"cancel":"cancelAuxiliaryUnit"},
    "Isomorphism.Enumeration.Tables.Price":{"scale":"serviceScale"},
    "GITheory.Auxiliary.SingleExponential.Rectangle.Pair":{"ringOf":"ringOf"},
    "GIReduce.Graph.Rooted.Seed.Group":{"swap_mem":"swap_mem"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Slots":{"atSlot":"atSlot","atSlot_one":"atSlot_one"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Relabel":{"changeOut":"changeOut"},
    "GIReduce.Vector.Execution.Tree":{"replay":"replay"},
    "GIReduce.Abelian.Types.NumberSites":{"indexOf":"indexOf"},
    "GIReduce.Table.Quartic.Price":{"scale":"scale"},
    "GITheory.Group.Height.Alignment.Supports":{"supportedEquiv":"supportedEquiv"},
    "GIReduce.Bound.Height.Rows.Orbit":{"rankedFiber":"rankedFiber"},
    "GIReduce.Bound.Ordinary.Enlarge.Side":{"kernelEquiv":"kernelEquiv"},
    "GIReduce.Bound.Ordinary.TopPrincipal.Formal.Wreath":{"step":"step","step_one":"step_one","step_mul":"step_mul","step_idle":"step_idle"},
    "GITheory.Group.Height.Outer.PSL2.Weyl":{"ij":"weylIndices"},
    "GITheory.Group.Height.Outer.PSL2.Normalize.Column":{"indices":"columnIndices"},
    "GITheory.Group.Height.Outer.PSL.Field.Coordinates":{"action":"coordinateAction"},
}
arity = {
    "GITheory.Abelian.Heavy.Normalizer.Dimension":["dimension_bounds"],
}
def adjust(name,text):
    for old,new in publics.get(name,{}).items():
        text,count = re.subn(r"^private ((?:noncomputable )?(?:theorem|lemma|def|abbrev) )"+re.escape(old)+r"(?![\w'])",r"\1"+old,text,flags=re.M)
        if count!=1: raise ValueError((name,old,count))
        if old!=new: text=re.sub(r'(?<![\w.])'+re.escape(old)+r'\b',new,text)
    for old in arity.get(name,[]):
        text,count = re.subn(r"^((?:noncomputable )?(?:theorem|lemma|def|abbrev) )"+re.escape(old)+r"(?![\w'])","set_option linter.unusedSectionVars false in\n"+r"\1"+old,text,flags=re.M)
        if count!=1: raise ValueError((name,old,count))
    if name in {"GIReduce.Vector.Affine.Search.Run"}:
        text = text.replace("namespace ", "set_option backward.proofsInPublic true\nset_option maxRecDepth 20000\nset_option maxHeartbeats 1400000\nnamespace ",1)
    if name == "GIReduce.Vector.Affine.Descent.Loop":
        text = text.replace("end Procedures", "alias exportedRunInduct := run.induct\nend Procedures")
    if name.startswith("GIReduce.Vector.Affine.Descent.") and name != "GIReduce.Vector.Affine.Descent.Loop":
        text = text.replace("using run.induct ", "using exportedRunInduct ")
    imports={
        "GITheory.Auxiliary.SingleExponential.Operators.Paths.Cell":["Mathlib.LinearAlgebra.FreeModule.Finite.Matrix"],
        "GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Commutant":["Mathlib.LinearAlgebra.FreeModule.Finite.Matrix"],
        "GITheory.Auxiliary.SingleExponential.Components.Subfields.Span":["Mathlib.RingTheory.SimpleRing.Congr"],
        "GITheory.Auxiliary.SingleExponential.Components.Simple":["Mathlib.RingTheory.SimpleRing.Congr"],
        "GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Independence":["Mathlib.LinearAlgebra.FreeModule.Finite.Matrix"],
        "GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitMatrix":["Mathlib.RingTheory.TensorProduct.Finite","Mathlib.LinearAlgebra.Basis.VectorSpace","Mathlib.LinearAlgebra.Dimension.Finite"],
        "GIReduce.Abelian.Types.SparseDialogue":["Mathlib.Tactic.Linarith"],
        "GIMachine.First.Lift.Action":["Mathlib.Logic.Equiv.Fin.Basic"],
        "GITheory.Bound.Diagonal.Twin":["Mathlib.Logic.Equiv.Fin.Basic"],
        "GIReduce.LogSquared.Positions.StackAction":["Mathlib.LinearAlgebra.FreeModule.Finite.Matrix"],
        "GITheory.LogSquared.Positions.DefectConjugate":["Mathlib.Tactic.Group"],
        "GITheory.Vector.Affine.Principal.Pairs":["Mathlib.Algebra.Module.Torsion.Field"],
        "GITheory.Vector.Affine.Principal.LayerSimple":["Mathlib.RingTheory.SimpleRing.Congr","Mathlib.RingTheory.SimpleRing.Matrix"],
    }
    for m in imports.get(name,[]):
        text = text.replace("module\n","module\npublic import "+m+"\n",1)
    if name == "GITheory.Auxiliary.Normalization.Divide":
        text = text.replace("u.valid.cap,?_,by simp [d]⟩","u.valid.cap,?_,?_⟩\n    rotate_left\n    · simp [d]")
    if name.startswith("GITheory.LogSquared.Polar."):
        text=text.replace("[gram,","[Models.gram,")
    if name == "GIReduce.Bound.LogSquared.BuildChain.Run":
        text = text.replace("namespace ", "set_option backward.proofsInPublic true\nset_option maxRecDepth 4500\nset_option maxHeartbeats 1600000\nnamespace ",1)
    if name == "GIReduce.Vector.Homogeneous.Quartic.System.Search":
        text = text.replace("private def relationDec", "def relationDec")
    if name == "GIReduce.Algebra.Finite.Cost.Transition.Power":
        text = text.replace("local instance : Bound B 16", "@[instance_reducible, local instance] def boundSixteen : Bound B 16")
    if name == "GIReduce.Algebra.Finite.Cost.Transition.Power":
        text = text.replace("namespace GI.", "set_option Elab.async false\nset_option backward.proofsInPublic true\nnamespace GI.")
    if name in ["GIReduce.Auxiliary.Residue.Coordinates"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name in ["GIReduce.Abelian.Types.Ordinary.Chart"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name in ["GIReduce.Bound.LogSquared.Affine.Walk"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option backward.proofsInPublic true\nset_option maxRecDepth 6200\nset_option maxHeartbeats 2400000", 1)
    if name in ["GIReduce.Vector.Affine.Principal.LayerSearch"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option backward.proofsInPublic true\nset_option maxRecDepth 12000\nset_option maxHeartbeats 2400000", 1)
    if name in ["GIReduce.Vector.Affine.Induced.Rows"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name in ["GIReduce.Vector.Affine.Digit.Cosets"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name == "GITheory.LogSquared.Models.Dispatched":
        text = text.replace("SpecialLinearGroup.mem_center_iff","Matrix.SpecialLinearGroup.mem_center_iff")
    if name == "GITheory.LogSquared.Models.MatrixCover":
        text = text.replace("SpecialLinearGroup.mem_center_iff","Matrix.SpecialLinearGroup.mem_center_iff")
    if name == "GIReduce.LogSquared.Tables.Paired":
        text = text.replace("SpecialLinearGroup.","Matrix.SpecialLinearGroup.")
    if name == "GIReduce.LogSquared.Coordinates.Prefixes":
        text = text.replace("[advance,pass]","[advance,Natural.pass]")
    if name == "GIReduce.LogSquared.Positions.BlockProjective":
        text = text.replace("rw [hB,Matrix.mul_assoc]","rw [hB]\n  exact Matrix.mul_assoc _ _ _")
    if name == "Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.MovingDispatch":
        text = text.replace("| .cut _ strict W => .task (a.movingTask ht W keep strict hn hu hs hc)","| .cut _ hsCut W => .task (a.movingTask ht W keep hsCut hn hu hs hc)")
    if name == "GIReduce.LogSquared.Coordinates.Pivots":
        text = text.replace("  rw [List.getElem_ofFn","  erw [List.getElem_ofFn")
    if name == "GIReduce.LogSquared.Coordinates.ReadInputs":
        text = text.replace("  rw [List.getElem_ofFn","  erw [List.getElem_ofFn")
    if name == "GIReduce.LogSquared.Positions.TreeCutCornerLayer":
        text = text.replace("abbrev over :","abbrev «over» :").replace(" := over q"," := «over» q").replace("  over c.π","  «over» c.π")
    if name == "Isomorphism.LogSquared.LocalRAM.Legs":
        text = text.replace("theorem recorded_legs","set_option maxHeartbeats 950000 in\ntheorem recorded_legs")
    if name in ["GIReduce.LogSquared.Coordinates.RowAxes"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name == "GIReduce.LogSquared.Positions.TreeDualRealize":
        text = text.replace("noncomputable section","noncomputable section\nset_option synthInstance.maxHeartbeats 180000")
    if name in ["Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Ports"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name == "Isomorphism.LogSquared.CarrierRAM.Capacity":
        text = text.replace("Poly.const 6","GI.RAM.Formula.Poly.const 6")
    if name == "Isomorphism.LogSquared.FrameRAM.GradeFields":
        text = text.replace("noncomputable section","noncomputable section\nset_option synthInstance.maxHeartbeats 180000")
    if name == "Isomorphism.LogSquared.FrameRAM.MultiplicityBand":
        text = text.replace("abbrev over :=","abbrev «over» :=")
    if name == "Isomorphism.LogSquared.FrameRAM.HomogeneousBasis":
        text = text.replace("noncomputable section","noncomputable section\nset_option synthInstance.maxHeartbeats 180000")
    if name == "Isomorphism.LogSquared.FrameRAM.MultiplicityChart":
        text = text.replace("FieldAction.install,over,grid","FieldAction.install,«over»,grid")
    if name in ["Isomorphism.LogSquared.BlockRAM.Ports"]:
        text = text.replace("@[expose] public section", "@[expose] public section\nset_option Elab.async false\nset_option backward.proofsInPublic true", 1)
    if name == "Isomorphism.LogSquared.FrameRAM.HomogeneousStorage":
        text = text.replace("noncomputable section","noncomputable section\nset_option synthInstance.maxHeartbeats 180000")
    if name == "Isomorphism.LogSquared.FrameRAM.SummandAssemblyAxes":
        text = text.replace("theorem over {","theorem «over» {").replace("  over (X :=","  «over» (X :=")
    return text


def convert(name, text):
    if re.search(r"^module$", text, re.M):
        return text
    if name in extra:
        text = "import " + extra[name] + "\n" + text
    for decl in expose.get(name, ()):
        if text.count("private " + decl) != 1:
            raise ValueError("Recheck helper visibility in " + name)
        text = text.replace("private " + decl, decl)
    if not re.search(r"^module$", text, re.M):
        end = list(imports.finditer(text))[-1].end()
        header = re.sub("^import ", "public import ", text[:end], flags=re.M)
        text = "module\n\n" + header + "\n\n@[expose] public section" + text[end:]
    if name == "GITheory.Group.LinearRoot.Index":
        # Two different private lemmas formerly shared the same short name.
        text = re.sub(r"\be\b", "indexDistinct", text)
    if name == "GITheory.FPT.Sporadic":
        # The kernel count check unfolds all 26 presentations.
        tc = Path("External/tau-ceti")
        files = sorted((tc / "TauCeti/GroupTheory/SpecificGroups/CFSG/Sporadic").rglob("*.lean"))
        full = "".join("import all " + ".".join(f.relative_to(tc).with_suffix("").parts)
                       + "\n" for f in files)
        text = text.replace("@[expose] public section", full + "\n@[expose] public section")
    if name.startswith("GIReduce.Algebra.Finite.Cost.Power.") and " from by" in text:
        # Solve the outParam in the public instance using the original tactic.
        text = text.replace("@[expose] public section",
                            "@[expose] public section\n\nset_option backward.proofsInPublic true")
    if name == "GITheory.Group.Linear.Family.Cost":
        # Preserve the existing parameter list of the single-factor estimate.
        text = text.replace("theorem single {", "set_option linter.unusedSectionVars false in\n"
                                                "theorem single {")
    return adjust(name, text)
