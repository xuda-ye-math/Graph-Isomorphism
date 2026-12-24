import GIReduce.Table.Quartic.Price
import GIReduce.Table.Quartic.Ordinary
import GIReduce.Table.Quartic.Shape
import GIReduce.Table.Quartic.Reserve

/-!
# Checks for the uniform listed table calculation

The width assertions concern every intermediate state. The listing test
exposes the exact chart chosen for each simple section. The total price
bound uses the same base and term for every record and degree and holds
even when the replies are incorrect.
-/

namespace GI.Verify.QuarticTable

open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Simple
open GI.Faithful (Numbered)

variable {d s k a : ℕ} {G : Type} [Group G]

theorem intermediate {x : ImageTask d k} (z : Radical.State x a) :
    Nat.card z.base.group ≤ x.b ^ 14 ∧
    (z.columns.map Radical.Column.count).sum ≤ 13 * Nat.clog 2 x.b ∧
    (z.base.group = ⊥ → z.columns.length ≤ 2 ∧
      (z.columns.map Radical.Column.count).sum ≤ 2 * Nat.clog 2 x.b) :=
  ⟨z.small_uniform,z.width_uniform,fun h => ⟨z.columns_le_two h,z.width_bot h⟩⟩

theorem only_numbered (r : Rates) (u : Joint.Section d s G) :
    u.seed.order ≤ 2 ^ (d^2) ∧
    ((locator r d).locate u).1 = .numbered u.seed.numbered (numbered u.seed) :=
  ⟨seed_order _,rfl⟩

theorem profile (r : Rates) (hd : 5 ≤ d) (x : ImageTask d 10) :
    let z := (prepare r x).z
    let m := Labels.marks hd z
    m = Canonical.marks z.columns ∧ m.active = Finset.univ ∧
      m.m ≤ 13 * Nat.clog 2 x.b + 1 ∧ m.n ≤ 13 * Nat.clog 2 x.b * 2 ^ (d^2) + 1 := by
  intro z m
  have hc := Canonical.prepared r x
  have he : m = Canonical.marks z.columns := Canonical.marks_eq hd z hc
  rw [he]
  exact ⟨rfl,Canonical.active _,Canonical.dimensions _ hc⟩

theorem ordinary (r : Rates) (hd : 5 ≤ d) {R : Numbered d s G} {t : Input G}
    (x : Residual R t 10) (f : Replies R (finalRates r d) t)
    (q : (finalRates r d).Request R t) (hq : q ∈ (expand r hd x).requests f) :
    q.val.problem.q = 1 ∧ q.val.extra = noExtra d ∧
    ∃ a b : GeneratorCoset G, q.val = (Pair.request (by omega) a b).overBase := by
  have h := expand_ordinary r hd x f q hq
  obtain ⟨_,a,b,he⟩ := expand_pairs r hd x f q hq
  exact ⟨h.1,h.2,a,b,he⟩

theorem unary_header (r : Rates) (hd : 5 ≤ d) {R : Numbered d s G} {t : Input G}
    (x : Residual R t 10) (f : Replies R (finalRates r d) t) :
    max (2 ^ (d^2)) (t.measure R) ≤ (expand r hd x).localCost f :=
  max_le (request_le_expand r hd x f) (packet_le_expand r hd x f)

theorem calculation (r : Rates) (hd : 5 ≤ d) (R : Numbered d s G) (t : Input G)
    (f : ∀ q : (tableRates r d).Request R t, q.val.Reply) :
    let D := (tables r hd).expand R t
    (∀ q ∈ D.requests f, q.val.Good s (f q)) → t.Good s (D.run f) :=
  tables_correct r hd R t f

theorem uniform (r : Rates) :
    ∃ p : Bound.Prices, ∀ d (hd : 5 ≤ d) {G : Type} [Group G] {s : ℕ}
        (R : Numbered d s G) (t : Input G) (f : ∀ q : (tableRates r d).Request R t, q.val.Reply),
      let D := (tables r hd).expand R t
      D.localCost f ≤ p.work.eval (2 ^ (d^2)) (t.measure R) ∧
      (D.requests f).length ≤ p.calls.eval (2 ^ (d^2)) (t.measure R) ∧
      ∀ q ∈ D.requests f, q.val.measure R ≤ p.bits.eval (2 ^ (d^2)) (t.measure R) := by
  refine ⟨prices r,?_⟩
  intro d hd G _ s R t f
  have h := tables_priced r hd R t f
  have hp := prices_bound (N := t.measure R) r hd
  exact ⟨h.1.trans hp.1,h.2.1.trans hp.2.1,fun q hq => (h.2.2 q hq).trans hp.2.2⟩

#print axioms intermediate
#print axioms only_numbered
#print axioms Labels.listed
#print axioms Labels.kernel
#print axioms local_listed
#print axioms lower_eq
#print axioms profile
#print axioms width_le
#print axioms ordinary
#print axioms unary_header
#print axioms calculation
#print axioms uniform

end GI.Verify.QuarticTable
