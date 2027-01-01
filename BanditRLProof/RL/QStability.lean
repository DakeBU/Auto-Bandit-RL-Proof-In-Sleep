import BanditRLProof.RL.QFailure
import BanditRLProof.RL.InverseGeometry

/-!
Agarwal et al., June 27, 2026. A repair for Lemma A.19(1), pp. 197–198. Bound the signed residual and compare
two admissible pairs through the supremum over an arbitrary nonempty action space.
-/

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- Weights satisfying both the Euclidean constraint and the uniform score cap. -/
def weights {S A : Type*} {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (W H : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ‖w‖ ≤ W ∧ ∀ s a, |w.ofLp ⬝ᵥ (φ s a).ofLp| ≤ H}

theorem prediction_gap {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ 1) :
    |u.ofLp ⬝ᵥ x.ofLp - v.ofLp ⬝ᵥ x.ofLp| ≤ dist u v := by
  rw [← sub_dotProduct,dist_eq_norm]
  exact (dot_bound (u-v) x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

theorem sup_gap {A : Type*} [Nonempty A] (f g : A → ℝ) (H r : ℝ)
    (hf : ∀ a, |f a| ≤ H) (hg : ∀ a, |g a| ≤ H) (he : ∀ a, |f a - g a| ≤ r) :
    |⨆ a, f a| ≤ H ∧ |(⨆ a, f a) - ⨆ a, g a| ≤ r := by
  have hu : BddAbove (Set.range f) := ⟨H,by rintro _ ⟨a,rfl⟩;exact (abs_le.mp (hf a)).2⟩
  have hv : BddAbove (Set.range g) := ⟨H,by rintro _ ⟨a,rfl⟩;exact (abs_le.mp (hg a)).2⟩
  obtain ⟨b⟩ := ‹Nonempty A›
  refine ⟨abs_le.mpr ⟨(abs_le.mp (hf b)).1.trans (le_ciSup hu b),
    ciSup_le fun i => (abs_le.mp (hf i)).2⟩,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · apply sub_le_iff_le_add.mpr
    exact ciSup_le fun i => (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (he i)).1).trans
      (add_le_add_right (le_ciSup hv i) r)
  · apply sub_le_iff_le_add.mpr
    exact ciSup_le fun i => (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (he i)).2).trans
      (add_le_add_right (le_ciSup hu i) r)

theorem loss_stability :
  ∀ {S A : Type*} [Nonempty A] {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (r : S → A → ℝ) (W H : ℝ),
    1 ≤ H → (∀ s a, ‖φ s a‖ ≤ 1) → (∀ s a, r s a ∈ Icc 0 1) →
    let C := weights φ W H
    ∀ u ∈ C, ∀ v ∈ C, ∀ z,
      |qLoss φ r u v z| ≤ 3 * H ∧
      ∀ u' ∈ C, ∀ v' ∈ C,
        |qLoss φ r u v z - qLoss φ r u' v' z| ≤ dist u u' + dist v v' := by
  intro S A ne d φ r W H hh hx hr C u hu v hv z
  have hs (v') (hv' : v' ∈ C) := sup_gap
    (fun a => v.ofLp ⬝ᵥ (φ z.2.2 a).ofLp) (fun a => v'.ofLp ⬝ᵥ (φ z.2.2 a).ofLp)
    H (dist v v') (hv.2 z.2.2) (hv'.2 z.2.2)
    (fun a => prediction_gap v v' _ (hx _ _))
  constructor
  · have ha := abs_le.mp (hu.2 z.1 z.2.1)
    have hb := abs_le.mp (hs v hv).1
    have hc := hr z.1 z.2.1
    unfold qLoss
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hh]
  · intro u' _ v' hv'
    unfold qLoss
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans (add_le_add (prediction_gap u u' _ (hx _ _)) (hs v' hv').2)

end BanditRLProof.RL.UniformLoss
