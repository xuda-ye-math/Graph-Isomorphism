set -euo pipefail
lean --version
lake --version
echo 'Single classification hypothesis, isolated from the native catalogue'
lake env lean -j2 -M 8600 -DwarningAsError=true --stdin <<'LEAN'
import Isomorphism.Quartic.OfCFSG
#print GI.CFSG
#print GI.Simple.ClassicalFamily
#print GI.Simple.ProjectiveLinear
#print GI.Simple.ProjectiveSymplectic
#print GI.Simple.ProjectiveUnitary
#print GI.Simple.ProjectiveOrthogonal
#print GI.Simple.SuzukiFamily
#print GI.Simple.SmallRee
#print GI.Simple.LargeRee
#print GI.Simple.SplitExceptional
#print GI.Simple.DiagramExceptional
#print TauCeti.SporadicName
#print TauCeti.SporadicName.Group
#print GI.CFSG.Factors
#print GI.CFSG.ExceptionalFactor
#check GI.CFSG.factors
#print GI.QuarticBudget
#print GI.UniformQuarticGI
#print GI.Answers
#print GI.Presents
#print GI.GraphEncoding
#print GI.DegreeBound
#print GI.Correct
#print GI.RAM.Program
#print GI.RAM.State.initial
#print GI.RAM.Test
#print GI.RAM.Op
#print GI.RAM.Op.apply
#print GI.RAM.Op.cost
#print GI.RAM.step
#print GI.RAM.Halts
#print GI.RAM.RunsIn
#print GI.RAM.run
#print GI.QuarticEvaluator.field
#print GI.QuarticEvaluator.labels
#print GI.QuarticEvaluator.rows
#print GI.QuarticEvaluator.wire
#check GI.fpt_of_cfsg
#check GI.quartic_of_cfsg
#check GI.quartic_explicit_of_cfsg
#check GI.quartic_run_of_cfsg
#check GI.quartic_joint_of_cfsg
#check GI.quartic_factor
#print axioms GI.fpt_of_cfsg
#print axioms GI.quartic_of_cfsg
#print axioms GI.quartic_explicit_of_cfsg
#print axioms GI.quartic_run_of_cfsg
#print axioms GI.quartic_joint_of_cfsg
#print axioms GI.quartic_factor
LEAN
echo 'Separate route with three catalogue inputs'
lake env lean -j2 -M 8600 -DwarningAsError=true --stdin <<'LEAN'
import Isomorphism.Quartic.Catalogue
#print CFSG.Blueprint.Catalog
#print GI.Simple.inner
#check GI.CFSG.factors_of_catalogue
#check GI.quartic_of_catalogue
#check GI.quartic_explicit_of_catalogue
#check GI.quartic_run_of_catalogue
#print axioms GI.CFSG.factors_of_catalogue
#print axioms GI.quartic_of_catalogue
#print axioms GI.quartic_explicit_of_catalogue
#print axioms GI.quartic_run_of_catalogue
LEAN
echo 'Completed both inspection commands.'
