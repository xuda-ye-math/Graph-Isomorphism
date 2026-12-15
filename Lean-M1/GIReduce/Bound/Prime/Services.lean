import GIReduce.Bound.Prime.Residual
import GIReduce.Bound.Layers.Services

/-!
# Intersection services after the scalar tests

The ordinary projection procedure is supplied by the refined search.
The same layer price pays for all its candidate normal closures.
-/

namespace GI.Faithful

structure PrimeServices (p : Parameters) (d : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  projection : PrimeProjection d p.index
  direct : LargeDirect d p.fallback

namespace PrimeServices

variable {d e : ℕ} {p : Parameters} (S : PrimeServices p d)

structure Correct : Prop where
  cut : S.cut.Correct
  ordinary : S.ordinary.Correct
  projection : S.projection.Correct
  direct : S.direct.Correct

structure Priced : Prop where
  cut : S.cut.Priced
  ordinary : S.ordinary.Priced
  projection : S.projection.Priced p.layers
  direct : S.direct.Priced p.direct

def lowered (h : S.Correct) (e : ℕ) : OrdinaryServices (p.withLayers e) d where
  cut := ⟨S.cut.expand⟩
  ordinary := ⟨S.ordinary.expand⟩
  projection := S.projection.extend h.projection e
  direct := S.direct

theorem correct (h : S.Correct) : (S.lowered h e).Correct where
  cut := h.cut
  ordinary := h.ordinary
  projection := S.projection.correct h.projection
  direct := h.direct

theorem priced (h : S.Correct) (hp : S.Priced) : (S.lowered h e).Priced where
  cut := hp.cut
  ordinary := hp.ordinary
  projection := S.projection.priced h.projection hp.projection
  direct := hp.direct

end PrimeServices
end GI.Faithful
