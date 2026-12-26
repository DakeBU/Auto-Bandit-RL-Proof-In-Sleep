import BanditRLProof.RL.EpisodeRemainder

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
The finite-episode vector factors through a finite prefix. Give Borel measurability under a second-countable target assumption and integrability under any trajectory probability without that extra assumption.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem episode_measurable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (r : X → ℝ) (γ : ℝ) (w : X → E) (T : ℕ) :
    Measurable (episodeVector r γ w T) := by
  have hm (t : ℕ) : Measurable (episodePay r γ T t) := by
    unfold episodePay
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((measurable_of_countable r).comp (measurable_pi_apply (t+j))).const_mul _
  unfold episodeVector
  exact Finset.measurable_fun_sum _ fun t _ =>
    measurable_const.smul ((hm t).smul ((measurable_of_countable w).comp (measurable_pi_apply t)))

theorem episode_integrable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν]
    (r : X → ℝ) (γ : ℝ) (w : X → E) (T : ℕ) :
    Integrable (episodeVector r γ w T) ν := by
  let p : (ℕ → X) → (Fin (T+1) → X) := fun ω i => ω i.val
  have hp : Measurable p := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  let g : (Fin (T+1) → X) → E := fun z =>
    episodeVector r γ w T (fun i => if h : i < T+1 then z ⟨i,h⟩ else z 0)
  have e : episodeVector r γ w T = g ∘ p := by
    funext ω
    apply episode_only_prefix
    intro i hi
    simp [p,show i < T+1 by omega]
  rw [e]
  have hi : Integrable g (ν.map p) := Integrable.of_finite
  exact hi.comp_measurable hp

end BanditRLProof.PolicyGradient
