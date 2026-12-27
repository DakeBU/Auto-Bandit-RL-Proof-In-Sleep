import BanditRLProof.RL.AscentProgress

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Theorem 10.3 with an explicit positive step. Rule out positive limiting advantages and identify the full-history optimum.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem covered_limit_nonpos {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (he : 0 < η) (θ : S → A → ℝ) (s : S) (hs : 0 < μ.real {s}) (a : A) (v : ℝ) :
    let z := gradientTrajectory (logitReturn P μ γ r) η θ
    letI := (show ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) from softmax_table_markov)
    Tendsto (fun t => advantage P r γ (softmaxTable (z t)) (s,a)) atTop (𝓝 v) → v ≤ 0 := by
  intro z
  letI : ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) := softmax_table_markov
  intro hv
  let b := fun (t : ℕ) (i : A) => advantage P r γ (softmaxTable (z t)) (s,i)
  let c := fun t => η * (1-γ)⁻¹ * visits (planMass P γ μ (softmaxTable (z t))) s
  refine row_limit_nonpos (fun t => z t s) b c (η * μ.real {s}) (η * (1-γ)⁻¹)
    (1-γ)⁻¹ (mul_pos he hs) (inv_pos.mpr (sub_pos.mpr hlt)).le ?_ ?_ ?_ ?_ a v hv
  · intro t
    exact ascent_scale P μ γ hγ hlt (softmaxTable (z t)) η he.le s
  · intro t i
    exact advantage_bound P (softmaxTable (z t)) γ hγ hlt r hr (s,i)
  · intro t
    simpa only [softmax_table_mass] using
      advantage_center P (softmaxTable (z t)) γ hγ hlt r hr s
  · intro t
    exact ascent_row_entry P μ γ hγ hlt r hr η θ t s

theorem theorem_10_3 {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (he : η ∈ Set.Ioc 0 ((1-γ)^3/8)) (θ : S → A → ℝ) (hμ : ∀ s, 0 < μ.real {s}) (s : S) :
    let z := gradientTrajectory (logitReturn P μ γ r) η θ
    letI := (show ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) from softmax_table_markov)
    Tendsto (fun t => stateValue P (softmaxTable (z t)) r γ s) atTop (𝓝 (topV P r γ s)) := by
  intro z
  letI : ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) := softmax_table_markov
  let π := fun t => softmaxTable (z t)
  letI : ∀ t, IsMarkovKernel (π t) := fun t => softmax_table_markov (z t)
  obtain ⟨v,hv⟩ := state_limit P π γ hγ hlt r hr
    (monotone_ascent_values P μ γ hγ hlt r hr η he.1.le θ)
  let b := fun x : S × A => r x + γ * (∫ y, v y ∂P x) - v x.1
  have hb := advantage_limit P π γ hγ hlt r hr v hv
  have hn : ∀ x, b x ≤ 0 := by
    rintro ⟨u,a⟩
    exact covered_limit_nonpos P μ γ hγ hlt r hr η he.1 θ u (hμ u) a _ (hb (u,a))
  have hopt := limiting_optimality P π γ hγ hlt r hr v hv b hb hn
  rw [← hopt]
  exact hv s

end BanditRLProof.PolicyGradient
