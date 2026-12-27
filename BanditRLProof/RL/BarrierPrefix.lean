import BanditRLProof.RL.BarrierReturnCeiling

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 123–124.
A witness for a small gradient of the training objective gives a value guarantee under the evaluation law when the weight is tuned to that law.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem barrier_prefix_witness {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (hu : ∀ s a, softmaxProbability (θ s) a = 1 / (Fintype.card A : ℝ))
    (κ β : ℝ) (hk : 0 < κ) (hb : 0 < β) (T : ℕ) (ht : 0 < T)
    (hs : gradientSmooth (tableObjective (barrierObjective (logitReturn P μ γ r) κ)) β)
    (hn : 2 * β * (1 / (1-γ)) / (κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)))^2 ≤ (T : ℝ)) :
    let J := barrierObjective (logitReturn P μ γ r) κ
    ∃ t < T, tableMagnitude (tableGradient J (gradientTrajectory J (1 / β) θ t)) ≤
      κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
  intro J
  exact tabular_ascent_threshold J β hb hs θ T ht (1 / (1-γ))
    (uniform_barrier_gap P μ γ hγ hlt r hr κ hk.le θ hu) _ (by positivity) hn

theorem tuned_stationary_value {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (σ : Kernel S A) [IsMarkovKernel σ]
    (hopt : stateValue P σ r γ = topV P r γ)
    (hc : ∀ u, μ.real {u} = 0 → visits (planMass P γ ρ σ) u = 0)
    (ε : ℝ) (he : 0 < ε) (z : S → A → ℝ) :
    let κ := barrierWeight γ ε (stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ)))
    tableMagnitude (tableGradient (barrierObjective (logitReturn P μ γ r) κ) z) ≤
      κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) →
      primalCost ρ (topV P r γ) - logitReturn P ρ γ r z ≤ ε := by
  intro κ hg
  letI := softmax_table_markov z
  have hM := occupancy_mismatch_unit P μ γ hγ hlt ρ σ hc
  have hk := (tuned_barrier_identity γ ε _ hlt he hM).2
  have h := theorem_10_4 P μ γ hγ hlt r hr κ _ z hg le_rfl ρ σ hopt hc
  change primalCost ρ (topV P r γ) - 2 * barrierWeight γ ε _ / (1-γ) * _ ≤ _ at h
  rw [hk] at h
  unfold logitReturn
  rw [initial_objective P _ ρ γ hγ hlt r hr]
  linarith

end BanditRLProof.PolicyGradient
