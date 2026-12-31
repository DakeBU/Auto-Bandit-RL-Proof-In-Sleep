import BanditRLProof.RL.AngleParameter

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Verify the linear model, its best mean and the conditional sign law.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem pair_legal (d : ℕ) (hd : 2 ≤ d) (w : Fin d → ℝ)
    (hw : w ∈ Set.range (pairWeight d)) :
    IsGreatest ((fun x => w ⬝ᵥ x) '' pairChoices d) (1/2:ℝ) ∧
      ∀ x ∈ pairChoices d, |w ⬝ᵥ x| ≤ 1/2 := by
  obtain ⟨θ,rfl⟩ := hw
  obtain ⟨hx,hv,ht⟩ := pair_top d hd θ
  refine ⟨⟨⟨_,hx,hv⟩,?_⟩,pair_mean_range d hd θ⟩
  rintro _ ⟨x,he,rfl⟩
  exact (ht x he).trans hv.le

theorem pair_prior_legal (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ w ∂pairPrior d, IsGreatest ((fun x => w ⬝ᵥ x) '' pairChoices d) (1/2:ℝ) ∧
      ∀ x ∈ pairChoices d, |w ⬝ᵥ x| ≤ 1/2 := by
  filter_upwards [pair_prior_range d] with w hw
  exact pair_legal d hd w hw

theorem pair_best_value (d : ℕ) (hd : 2 ≤ d) (w : Fin d → ℝ)
    (hw : w ∈ Set.range (pairWeight d)) :
    sSup ((fun x => w ⬝ᵥ x) '' pairChoices d) = (1/2:ℝ) := by
  exact (pair_legal d hd w hw).1.csSup_eq

theorem pair_reward_law (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ w ∂pairPrior d, ∀ x ∈ pairChoices d,
      IsProbabilityMeasure (signExperiment (w ⬝ᵥ x)) ∧
      (∫ b, BanditRLProof.FixedRegression.rewardSign b ∂signExperiment (w ⬝ᵥ x)) = w ⬝ᵥ x ∧
      (∫ b, BanditRLProof.FixedRegression.rewardSign b - w ⬝ᵥ x ∂signExperiment (w ⬝ᵥ x)) = 0 ∧
      ProbabilityTheory.HasSubgaussianMGF
        (fun b => BanditRLProof.FixedRegression.rewardSign b - w ⬝ᵥ x) 1 (signExperiment (w ⬝ᵥ x)) := by
  filter_upwards [pair_prior_legal d hd] with w hw
  intro x hx
  have hu := hw.2 x hx
  exact ⟨sign_law_probability _ hu,sign_law_expectation _ hu,
    sign_law_center _ hu,sign_law_mgf _ hu⟩

end BanditRLProof.RL.AngularLower
