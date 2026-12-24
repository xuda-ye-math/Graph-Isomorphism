import Isomorphism.LogSquared.TableCount

/-!
# Preserving the row count under projection and relabeling

A failed conversion makes no request. Every other conversion uses
one reply. Relabeling preserves the whole list with multiplicity.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Vector.Homogeneous.Terminal.Translate.Enumeration
open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G α : Type} [Group G] {k s n d : ℕ}
    {R : Numbered k s G} {r r' : Rates} {t : Tables.Input G}

theorem calls (q : Cmd R r' t α) (f : ∀ w : Call d r n G k, w.val.Reply) :
    ((apply q).requests f).length ≤ (q.requests (Query.induced convert f)).length := by
  rw [apply,Query.requests_substitute]
  refine (Query.flatMap_length_le _ _ 1 ?_).trans (Nat.mul_one _).le
  intro w _
  unfold convert
  split
  · exact le_rfl
  exact Nat.zero_le _

end GI.Vector.Homogeneous.Terminal.Translate.Enumeration

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration
open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G L : Type} [Group G] [Group L] {d k s n e b : ℕ}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (μ : G →* L)
    (t : Tables.Input G) (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)
    (hv : Visible μ t) (hn : t.measure R ≤ n)

def Broad (z : ℕ) : Prop :=
  ∀ f, WideBound (μ := μ) M (Relabel.presentation d R) t hd (Nat.le_add_right _ _) hg f z

theorem general_calls {z : ℕ} (hz : 1 ≤ z) (hw : Broad M R μ t hd hg z)
    (f : ∀ w : Call d (rates r.operation (outer r e b)) n G k, w.val.Reply) :
    (((general M R μ t hd hk hg hv hn).body).requests f).length ≤
      t.rows * (t.rows^3*z + 1) := by
  let q := program M (Relabel.presentation d R) t hd (Nat.le_add_right _ _) hg hv
  change ((Relabel.apply hk (Translate.Enumeration.apply q)).requests f).length ≤ _
  rw [Relabel.requests,List.length_map]
  exact (Translate.Enumeration.calls q _).trans
    (program_calls M _ t hd _ hg hv _ le_rfl hz (hw _))

theorem small_rows (ht : t.rows ≤ d) : Broad M R μ t hd hg 1 :=
  fun _ => narrow_bound M _ t hd _ hg _ ht

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
end
