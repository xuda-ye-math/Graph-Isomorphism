import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Task
import GIReduce.Bound.Ordinary.Layers.Budget

/-!
# A uniform ordinary allowance for the orbit equations

Extend the size, local degree, and prices by explicit monomials.
The ambient order allowance and the small-index exponent are
unchanged. A previously available matching service remains usable.
-/

namespace GI.Faithful.Ordinary.Rules

open GI.Bound GI.Tables

variable (c : Rules) (r : Rates) (a : ℕ)

def withOrbitEntries := c.enlarged
  { work := (OrbitSolver.totalWork r a).plus c.prices.work
    calls := (OrbitSolver.batchCalls r a).plus c.prices.calls
    bits := (OrbitSolver.bits r a).plus c.prices.bits }
  ((OrbitSolver.base r a).plus c.base)

variable {d : ℕ} (j : Internal d)

theorem orbitEntries_bits :
    (OrbitSolver.bits r a).eval (Scales.mk d).P j.measure +
      c.prices.bits.eval (Scales.mk d).P j.measure ≤
    (c.withOrbitEntries r a).prices.bits.eval (Scales.mk d).P j.measure :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem orbitEntries_base :
    (OrbitSolver.base r a).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) +
      c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ≤
    (c.withOrbitEntries r a).base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j)

theorem orbitEntries_calls :
    (OrbitSolver.batchCalls r a).eval (Scales.mk d).P j.measure +
      c.prices.calls.eval (Scales.mk d).P j.measure ≤
    (c.withOrbitEntries r a).prices.calls.eval (Scales.mk d).P j.measure :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem orbitEntries_work :
    (OrbitSolver.totalWork r a).eval (Scales.mk d).F j.measure +
      c.prices.work.eval (Scales.mk d).F j.measure ≤
    (c.withOrbitEntries r a).prices.work.eval (Scales.mk d).F j.measure :=
  Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem orbitEntries_support : OrbitSolver.Support (c.withOrbitEntries r a) r a j :=
  ⟨(Nat.le_add_right _ _).trans (c.orbitEntries_bits r a j),
    (Nat.le_add_right _ _).trans (c.orbitEntries_base r a j)⟩

theorem orbitEntries_ambient : (c.withOrbitEntries r a).ambient = c.ambient := by
  rw [withOrbitEntries,enlarged]

theorem orbitEntries_index : (c.withOrbitEntries r a).index = c.index := by
  rw [withOrbitEntries,enlarged]

variable {j}

theorem orbitEntries_allowed {F : Frame j} {u : Short d} (h : F.Allowed c u) :
    F.Allowed (c.withOrbitEntries r a) u :=
  ⟨h.bits.trans ((Nat.le_add_left _ _).trans (c.orbitEntries_bits r a j)),by
    rw [orbitEntries_ambient]
    exact h.top,
    h.degree.trans (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans
      (c.orbitEntries_base r a j))),by
      rw [orbitEntries_index]
      exact h.index⟩

def orbitEntries_kit {c₀ : Rules} {b : ℕ} (s : Matching.Kit c₀ c r j a b) :
    Matching.Kit c₀ (c.withOrbitEntries r a) r j a b :=
  let hu := (Nat.le_add_left _ _).trans (c.orbitEntries_bits r a j)
  let hv := (Nat.le_add_left _ _).trans (c.orbitEntries_base r a j)
  { prior :=
      { support := ⟨s.prior.support.bits.trans hu,s.prior.support.degree.trans hv⟩
        order := s.prior.order
        affine := s.prior.affine
        price := s.prior.price
        packet := s.prior.packet.trans hu
        ambient := s.prior.ambient.trans (c.orbitEntries_ambient r a).symm
        index := s.prior.index.trans (c.orbitEntries_index r a).symm }
    extra :=
      { support := ⟨s.extra.support.bits.trans hu,s.extra.support.degree.trans hv⟩
        ambient := s.extra.ambient.trans (c.orbitEntries_ambient r a).symm
        index := s.extra.index.trans (c.orbitEntries_index r a).symm }
    service := s.service
    correct := s.correct
    priced := s.priced }

end GI.Faithful.Ordinary.Rules
