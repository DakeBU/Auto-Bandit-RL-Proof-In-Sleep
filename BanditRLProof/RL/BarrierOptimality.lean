import BanditRLProof.RL.StateMismatch

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–123.
Theorem 10.4 with finite mismatch. Compare with any covered stationary policy, specialize to any covered optimal comparator, and fix a single optimal comparator for all evaluation laws under full support.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem barrier_comparison {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ ε : ℝ) (θ : S → A → ℝ)
    (hg : tableMagnitude (tableGradient (barrierObjective (logitReturn P μ γ r) κ) θ) ≤ ε)
    (he : ε ≤ κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (σ : Kernel S A) [IsMarkovKernel σ]
    (hcover : ∀ u, μ.real {u} = 0 → visits (planMass P γ ρ σ) u = 0) :
    letI := softmax_table_markov θ
    primalCost ρ (stateValue P σ r γ) - primalCost ρ (stateValue P (softmaxTable θ) r γ) ≤
      2 * κ / (1-γ) * stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ)) := by
  letI := softmax_table_markov θ
  have hk : 0 ≤ κ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))).mp
      ((Real.sqrt_nonneg _).trans (hg.trans he))
    simpa only [zero_mul] using h
  have hw := weighted_advantage (fun u => μ.real {u}) (fun _ => measureReal_nonneg)
    (planMass P γ ρ σ) (average_flow P σ hγ hlt ρ).1.1 hcover
    (advantage P r γ (softmaxTable θ)) κ hk
    (small_barrier_advantage P μ γ hγ hlt r hr κ ε θ hg he)
  rw [stationary_difference P r γ ρ σ hr hγ hlt (softmaxTable θ)]
  exact (div_le_div_of_nonneg_right hw (by linarith : 0 ≤ 1-γ)).trans_eq (by ring)

theorem theorem_10_4 {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ ε : ℝ) (θ : S → A → ℝ)
    (hg : tableMagnitude (tableGradient (barrierObjective (logitReturn P μ γ r) κ) θ) ≤ ε)
    (he : ε ≤ κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (σ : Kernel S A) [IsMarkovKernel σ]
    (hopt : stateValue P σ r γ = topV P r γ)
    (hcover : ∀ u, μ.real {u} = 0 → visits (planMass P γ ρ σ) u = 0) :
    letI := softmax_table_markov θ
    primalCost ρ (topV P r γ) - 2 * κ / (1-γ) * stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ)) ≤
      primalCost ρ (stateValue P (softmaxTable θ) r γ) := by
  letI := softmax_table_markov θ
  rw [← hopt,sub_le_comm]
  exact barrier_comparison P μ γ hγ hlt r hr κ ε θ hg he ρ σ hcover

theorem barrier_full_support {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ ε : ℝ) (θ : S → A → ℝ)
    (hg : tableMagnitude (tableGradient (barrierObjective (logitReturn P μ γ r) κ) θ) ≤ ε)
    (he : ε ≤ κ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)))
    (hfull : ∀ u, 0 < μ.real {u}) :
    ∃ σ : Kernel S A, ∃ inst : IsMarkovKernel σ,
      letI := inst
      letI := softmax_table_markov θ
      stateValue P σ r γ = topV P r γ ∧
        ∀ (ρ : Measure S) [IsProbabilityMeasure ρ],
          primalCost ρ (topV P r γ) - 2 * κ / (1-γ) * stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ)) ≤
            primalCost ρ (stateValue P (softmaxTable θ) r γ) := by
  obtain ⟨f,hf,_⟩ := DiscountedRL.simultaneous P r γ hr hγ hlt inferInstance
  let σ := Kernel.deterministic f (measurable_of_countable f)
  have hv : stateValue P σ r γ = topV P r γ :=
    funext fun s => (hf s).1.trans (hf s).2
  refine ⟨σ,inferInstance,hv,?_⟩
  intro ρ _
  exact theorem_10_4 P μ γ hγ hlt r hr κ ε θ hg he ρ σ hv
    (fun u hz => False.elim ((hfull u).ne' hz))

end BanditRLProof.PolicyGradient
