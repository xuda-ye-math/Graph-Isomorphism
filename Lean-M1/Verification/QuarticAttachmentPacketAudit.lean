import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Columns
import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Scale

/-!
# Auditing the transmitted attachment

These checks cover parsing, random access and the price of the whole
packet at the installed rates. They do not assume a RAM implementation
of the subsequent projection and matching steps.
-/

namespace GI.Verification.QuarticAttachmentPacketAudit

open GI.Quartic.Large.Linear.Jobs

#print axioms Transport.Cursor.lookup
#print axioms Transport.Cursor.atLabel
#print axioms Join.Data.word
#print axioms Join.Data.read
#print axioms Join.Data.count
#print axioms Join.Data.projector
#print axioms Join.Data.image
#print axioms Join.Data.cell
#print axioms Join.Query.blocks
#print axioms Join.Query.size
#print axioms Join.Query.packet_poly
#print axioms Join.Query.price
#print axioms Join.Query.word_eq
#print axioms Join.Query.fits
#print axioms GI.Quartic.Model.Reduced.Installed.attachment_cost

end GI.Verification.QuarticAttachmentPacketAudit
