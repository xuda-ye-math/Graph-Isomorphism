import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Numbered
import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Installed

/-!
# From the orbit list to physical request indices

The projected table and enlarged chart use the very same enumeration as
the stored packet. The check on the last three signatures also exposes
the hypotheses at the graph interface after this change of coordinates.
-/

namespace GI.Verification.QuarticAttachmentOrderAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Large.Linear.Jobs
open GI.Quartic.Model.Reduced.Installed

#print axioms GI.AttachmentOrder.ofList
#print axioms GI.Faithful.Ordinary.Frame.Quartic.FullAttachment.ordered
#print axioms labels_orbit
#print axioms label_number
#print axioms Join.ordinal_get
#print axioms Join.top_index
#print axioms Join.local_index
#print axioms Join.visible_label
#print axioms Join.projected_cell
#print axioms Join.projected_action
#print axioms Join.projected_generator
#print axioms Join.roster_labels
#print axioms Join.roster_owner
#print axioms enumeration_of_live

#check @installedAt
#check @enumeration_of_live
#check @GI.UniformEnumerationGI

end GI.Verification.QuarticAttachmentOrderAudit
