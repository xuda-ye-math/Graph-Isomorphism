import GIMachine.Quartic.Aligned.Common.Decoder

/-!
# A call that passes the two top tests

The common solver works on the subgroup of pairs with matching top.
Its faithful permutation representation consists of two disjoint
blocks. Projection to the first block recovers the action of the first
factor, including the subgroup embedding used by the decoder.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Faithful.Linked.CommonData GI.Tables

structure Call where
  J : Job
  hU : J.First
  hV : J.Second

namespace Call

variable (c : Call)

noncomputable abbrev K := (c.J.C.board c.J.T c.J.U c.hU).Pairs (c.J.C.board c.J.T c.J.V c.hV)
noncomputable abbrev B := c.J.pair c.hU c.hV
noncomputable abbrev fst := c.J.C.firstMap c.J.T c.J.U c.J.V c.hU c.hV
noncomputable abbrev snd : c.K →* c.J.H :=
  (listGroup c.J.V.generators).subtype.comp
    ((MonoidHom.snd _ _).comp (c.K.subtype))

noncomputable def decoder : Decoder where
  d := c.J.d
  width := c.J.width
  G := c.J.H
  K := c.K
  host := c.J.C.host
  fst := c.fst
  snd := c.snd
  offset := c.J.U.rep

theorem cover_eq : c.decoder.cover = c.B.cover := rfl

noncomputable abbrev decode := c.decoder.decode
noncomputable abbrev decodeInput := c.decoder.decodeInput
noncomputable abbrev decodeOutput := c.decoder.decodeOutput

end Call
end GI.RAM.Quartic.Aligned.Common
