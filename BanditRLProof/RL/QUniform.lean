import BanditRLProof.RL.QStability
import BanditRLProof.RL.DeviationTransfer
import BanditRLProof.RL.WeightNet

/-!
Agarwal et al., June 27, 2026. A sufficient replacement for the Q-loss conclusion of Lemma A.19(1), pp. 197–198.
The finite internal net supplies a single measurable event for all admissible pairs.
-/

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- Corrected two-sided radius with both approximation errors retained. -/
def qRadius (d m : ℕ) (W H p : ℝ) : ℝ :=
  3 * H * Real.sqrt (2 * (2 * (d:ℝ) * Real.log (1 + 4 * W * m) +
    Real.log (2 / p)) / m) + 2 / m

theorem q_uniform :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (r : S → A → ℝ)
    (ν : Measure (S × A × S)) [IsProbabilityMeasure ν] (W H p : ℝ) (m : ℕ),
    0 ≤ W → 1 ≤ H → 0 < p → p < 1 → 0 < m →
    (∀ s a, ‖φ s a‖ ≤ 1) → (∀ s a, r s a ∈ Icc 0 1) →
    let C := weights φ W H
    (∀ u ∈ C, ∀ v ∈ C, Measurable (qLoss φ r u v)) →
    let μ := Measure.pi (fun _ : Fin m => ν)
    ∃ E : Set (Fin m → S × A × S), MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
      ∀ D ∈ E, (⨆ u : ↥C, ⨆ v : ↥C, deviation ν (qLoss φ r u.val v.val) D) ≤
        qRadius d m W H p := by
  intro S A ms ma ne d φ r ν prob W H p m hw hh hp hp' hm hx hr C hf μ
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := by
    refine ⟨by simpa using hw,?_⟩
    intro s a
    simpa using (zero_le_one.trans hh)
  haveI : Nonempty ↥C := ⟨⟨0,hzero⟩⟩
  obtain ⟨N,hn,hsub,hnet,_,hlog⟩ :=
    pair_net C W p m ⟨_,hzero⟩ hw (fun _ h => h.1) hm hp
  haveI : Nonempty ↥N := by
    obtain ⟨u,hu⟩ := hn
    exact ⟨⟨u,hu⟩⟩
  let f := fun a : ↥N × ↥N => qLoss φ r a.1.val a.2.val
  have hs := loss_stability φ r W H hh hx hr
  have hH : 0 ≤ 3 * H := by positivity
  obtain ⟨E,he,hprob,hgood⟩ := finite_class ν m (3*H) p f hm hH hp hp'
    (fun a => hf _ (hsub a.1.property) _ (hsub a.2.property))
    (fun a z => (hs _ (hsub a.1.property) _ (hsub a.2.property) z).1)
  have hint (u) (hu : u ∈ C) (v) (hv : v ∈ C) : Integrable (qLoss φ r u v) ν := by
    exact Integrable.of_bound (hf u hu v hv).aestronglyMeasurable (3*H)
      (Filter.Eventually.of_forall fun z => by simpa using (hs u hu v hv z).1)
  refine ⟨E,he,hprob,?_⟩
  intro D hD
  refine ciSup_le fun u => ciSup_le fun v => ?_
  obtain ⟨a,ha,hua⟩ := hnet u.val u.property
  obtain ⟨b,hb,hvb⟩ := hnet v.val v.property
  let j : ↥N × ↥N := (⟨a,ha⟩,⟨b,hb⟩)
  have ht := deviation_transfer ν D _ _ (1/(m:ℝ)) hm (by positivity)
    (hint _ u.property _ v.property) (hint a (hsub ha) b (hsub hb)) (by
      intro z
      apply ((hs _ u.property _ v.property z).2 a (hsub ha) b (hsub hb)).trans
      apply (add_le_add hua hvb).trans
      exact le_of_eq (by ring))
  apply ht.trans
  unfold qRadius
  have hbound := (le_ciSup (Finite.bddAbove_range
    (fun i : ↥N × ↥N => deviation ν (f i) D)) j).trans (hgood D hD)
  rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,← pow_two] at hbound
  apply add_le_add _ (le_of_eq (by ring))
  apply hbound.trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by norm_num)) (Nat.cast_nonneg _))) hH

end BanditRLProof.RL.UniformLoss
