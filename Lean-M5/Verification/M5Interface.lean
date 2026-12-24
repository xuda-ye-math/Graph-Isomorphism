module

import Verification.M5Audit

/-!
# A client of the complete M5 interface

Show the definitions behind the theorem, its cost receipt and the boundary
for downstream services. This file is outside the dependency graph of the
proof and cannot supply hypotheses to it.
-/

set_option format.width 108

#print GI.CFSG
#print GI.DegreeBound
#print GI.GraphEncoding
#print GI.Presents
#print GI.LogSquaredBudget
#print GI.FullBound
#print GI.FullAnswers
#print GI.FullCorrect
#print GI.GeneratesAut
#print GI.RAM.RunsIn
#print GI.Verification.M5.Literal
#print GI.LogSquared.Recount.Receipt
#print GI.LogSquared.Explicit.Uniform
#print GI.LogSquared.Explicit.Bound
#print GI.LogSquared.Wide.Wire.LeafPlay.VectorTransport
#print GI.LogSquared.Wide.Wire.LeafPlay.AllVectors
#print GI.LogSquared.Wide.Wire.LeafPlay.Root.TensorSpec
#print GI.LogSquared.Wide.Wire.LeafPlay.Root.ElementarySpec
#print GI.LogSquared.Wide.Wire.LeafPlay.Root.SurveySpec
#print GI.LogSquared.Wide.Wire.LeafPlay.Root.SlotSpec

#check GI.log_squared_full_joint_of_cfsg
#print axioms GI.log_squared_full_joint_of_cfsg

#check GI.log_squared_recount_of_cfsg
#print axioms GI.log_squared_recount_of_cfsg

#check GI.log_squared_ranges_of_cfsg
#print axioms GI.log_squared_ranges_of_cfsg

#check GI.log_squared_explicit_of_cfsg
#print axioms GI.log_squared_explicit_of_cfsg

#check GI.log_squared_services_of_cfsg
#print axioms GI.log_squared_services_of_cfsg

#check GI.log_squared_vectors_of_cfsg
#print axioms GI.log_squared_vectors_of_cfsg

#check GI.log_squared_all_vectors_of_cfsg
#print axioms GI.log_squared_all_vectors_of_cfsg

#check GI.LogSquared.Wide.Wire.LeafPlay.Root.survey
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.Root.survey

#check GI.LogSquared.Wide.Wire.LeafPlay.Root.tensorProgram
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.Root.tensorProgram

#check GI.Verification.M5.checked
#print axioms GI.Verification.M5.checked

#check GI.Verification.M5.signatures
#print axioms GI.Verification.M5.signatures
