import GITheory.Bound.Quartic.Local
import GITheory.Bound.Quartic.Tree

/-!
# Independent checks of the numerical quartic estimates

The statements expose the factorial, Luks fee, fixed quantifier order and
every tree edge inequality. No choice of a solver enters these checks.
-/

namespace GI.Verification.QuarticScaleAudit

open GI.Quartic GI.Faithful

theorem scales (d : ℕ) (hd : 5 ≤ d) :
    d.factorial ≤ 2 ^ (d ^ 2) ∧
    (max 2 (Nat.clog 2 d.factorial)) ^ 3 ≤ 64 * d ^ 4 ∧
    (2 : ℕ) ^ (d ^ 2) ≤ 2 ^ (d ^ 4) :=
  ⟨factorial_le_request d, eta_cube hd, request_le_work d⟩

theorem positions (c : ℕ) : ∃ A : ℕ, ∀ d D m ℓ : ℕ, 5 ≤ d → 2 ^ D ≤ m →
    ℓ ≤ 20282 * max 2 (Nat.clog 2 d.factorial) →
    2 ^ (c * (D + ℓ ^ 3)) ≤ 2 ^ (A * d ^ 4) * m ^ c := by
  refine ⟨c * (64 * 20282 ^ 3), ?_⟩
  intro d D m ℓ hd hD hℓ
  rw [Nat.mul_comm _ (d ^ 4), Nat.pow_mul 2 (d ^ 4)]
  exact classified_local_cost hd hD hℓ c

theorem local_string (a b : ℕ) : ∃ A : ℕ, ∀ d N n L : ℕ,
    5 ≤ d → 16 ≤ N → n ≤ 2 ^ (d ^ 2 * a) * (Nat.clog 2 N + 1) ^ b → L ≤ 2 * n →
    6640 * (n + 1) ^ (3 * (9409 * d ^ 2 + Nat.log 2 n + 1) + 5) +
      60 * L * (n + 1) ^ 2 ≤ 2 ^ (A * d ^ 4) * N ^ 2 := by
  refine ⟨luksExponent a b, ?_⟩
  intro d N n L hd hN hn hL
  rw [Nat.pow_mul] at hn
  rw [Nat.mul_comm _ (d ^ 4), Nat.pow_mul 2 (d ^ 4)]
  exact luks_cost hd hN hn hL

/-- The exponent of the direct-call ceiling is fixed before both
intermediate sizes and the three actual degrees are supplied. -/
theorem two_reductions (a b c e f g : ℕ) : ∃ A : ℕ, ∀ d s N l v : ℕ,
    5 ≤ d → 1 < s → 2 ^ (d ^ 2) < s + 2 →
    N ≤ 2 ^ (d ^ 2 * a) * (s + 2) ^ b →
    (l + 1) ^ 2 ≤ s * (2 ^ (d ^ 2 * c) * (Nat.clog 2 (s + 2) + 1) ^ e) ^ 2 →
    v ≤ (l + 1) * (2 ^ (d ^ 2 * f) * (Nat.clog 2 N + 1) ^ g) →
    s ^ 3 < v ^ 4 → v ≤ 2 ^ (d ^ 2 * A) := by
  let p : DomainBounds := ⟨⟨a,b⟩,⟨c,e⟩,⟨f,g⟩⟩
  refine ⟨fallbackPower p.candidate.param p.candidate.size, ?_⟩
  intro d s N l v hd hs hp hN ho hv hf
  rw [Nat.pow_mul 2 (d ^ 2)] at hN ho hv ⊢
  exact rejected_degree hd (two_pass (p := p) (l := l) hd hN ho hv)
    (direct_iff.mpr ⟨hs,hp,hf⟩)

private def admissible (d a b e k : ℕ) : Tree → Prop
  | .node s w n f =>
    n ≤ 2 ^ (a * d ^ 2) * (s + 2) ^ b ∧ w ≤ 2 ^ (e * d ^ 4) * (s + 2) ^ k ∧
    ∀ i, 1 < s ∧ 2 ^ (d ^ 2) < s + 2 ∧ (f i).degree ^ 4 ≤ s ^ 3 ∧
      admissible d a b e k (f i)

private theorem read_tree {d a b e k : ℕ} (t : Tree) (h : admissible d a b e k t) :
    t.Branches (requestScale d) a b ∧ t.Local (workScale d ^ e) k := by
  induction t with
  | node s w n f ih =>
    rw [admissible] at h
    obtain ⟨hn,hw,hc⟩ := h
    rw [Nat.mul_comm a, Nat.pow_mul] at hn
    rw [Nat.mul_comm e, Nat.pow_mul] at hw
    rw [Tree.Branches, Tree.Local]
    exact ⟨⟨hn,fun i => ⟨recurse_iff.mpr ⟨(hc i).1,(hc i).2.1,(hc i).2.2.1⟩,
      (ih i (hc i).2.2.2).1⟩⟩,⟨hw,fun i => (ih i (hc i).2.2.2).2⟩⟩

theorem tree (a b e k : ℕ) : ∃ B : ℕ, ∀ (d : ℕ) (t : Tree),
    admissible d a b e k t → t.cost ≤ 2 ^ (e * d ^ 4) * (t.degree + 2) ^ B := by
  refine ⟨k + 1 + 4 * (2 * (a + b)), ?_⟩
  intro d t h
  obtain ⟨hb,hw⟩ := read_tree t h
  simpa only [QuarticBudget,Nat.one_mul] using tree_cost hb hw

example : route (requestScale 5) 0 0 = .trivial ∧
    route (requestScale 5) 1 2 = .trivial ∧
    route (requestScale 5) (2 ^ 25 - 2) 8 = .small ∧
    route (requestScale 5) (2 ^ 25 - 1) 0 = .recurse ∧
    route (requestScale 5) (2 ^ 28) (2 ^ 21) = .recurse ∧
    route (requestScale 5) (2 ^ 28) (2 ^ 21 + 1) = .direct := by decide

#print axioms scales
#print axioms positions
#print axioms local_string
#print axioms two_reductions
#print axioms tree
#print axioms GI.Quartic.local_log_cost
#print axioms GI.Quartic.batch_cost
#print axioms GI.Quartic.small_transport
#print axioms GI.Quartic.luks_direct
#print axioms GI.Quartic.threshold_iff
#print axioms GI.Quartic.small_limit
#print axioms GI.Quartic.rejected_limit
#print axioms GI.Quartic.route_spec
#print axioms GI.Quartic.tree_cost

end GI.Verification.QuarticScaleAudit
