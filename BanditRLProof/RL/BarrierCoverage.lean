import BanditRLProof.RL.BarrierStationarity

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–123.
Apply the actual barrier gradient and the normalized visit lower bound. Multiply the advantage by initial training mass to avoid division at states of zero mass.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem small_barrier_advantage {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ ε : ℝ) (θ : S → A → ℝ)
    (hg : tableMagnitude (tableGradient (barrierObjective (logitReturn P μ γ r) κ) θ) ≤ ε)
    (he : ε ≤ κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)))
    (s : S) (a : A) :
    letI := softmax_table_markov θ
    μ.real {s} * advantage P r γ (softmaxTable θ) (s,a) ≤
      2 * κ / (Fintype.card S : ℝ) := by
  letI := softmax_table_markov θ
  have hn : 0 < (Fintype.card S : ℝ) := by positivity
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  have hk : 0 ≤ κ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))).mp
      ((Real.sqrt_nonneg _).trans (hg.trans he))
    simpa only [zero_mul] using h
  have hw : μ.real {s} ≤ (1-γ)⁻¹ * visits (planMass P γ μ (softmaxTable θ)) s := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < 1-γ),mul_comm]
    exact visit_lower P (softmaxTable θ) μ γ hγ hlt s
  have h := (le_abs_self _).trans ((table_coordinate_le _ s a).trans (hg.trans he))
  rw [barrier_advantage P μ γ hγ hlt r hr κ θ s a] at h
  rw [mul_div_assoc]
  apply barrier_scaled_gap (κ / (Fintype.card S : ℝ)) _
    (softmaxProbability (θ s) a) _ (1 / (Fintype.card A : ℝ)) _
    (by positivity) (softmaxProbability_pos _ _) (measureReal_nonneg) hw (by positivity)
  rw [show κ / (Fintype.card S : ℝ) * (1 / (Fintype.card A : ℝ)) / 2 =
    κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) by ring]
  simpa only [mul_assoc] using h

end BanditRLProof.PolicyGradient
