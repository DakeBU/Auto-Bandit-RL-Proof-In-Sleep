import BanditRLProof.RL.AscentProgress
import Tests.AscentScale
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.AscentProgressCanary

open BanditRLProof.PolicyGradient Tests.AscentScaleCanary

def atLow (t : ℕ) := softmaxTable (fromLow t)

instance atLow_markov (t : ℕ) : IsMarkovKernel (atLow t) := softmax_table_markov _

theorem low_monotone : Monotone (fun t => stateValue absorb (atLow t) mark 0 false) :=
  monotone_ascent_values absorb (Measure.dirac false) 0 le_rfl zero_lt_one
    mark mark_range (1/8) (by norm_num) 0 false

theorem missing_value (t : ℕ) : stateValue absorb (atLow t) mark 0 true = 1/2 := by
  obtain ⟨hv,hq⟩ := stationary_consistency absorb (atLow t) mark_range le_rfl zero_lt_one
  rw [hv,integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have h : fromLow t true = 0 := funext (untouched t)
  simp only [smul_eq_mul,hq,zero_mul,add_zero]
  unfold atLow
  rw [softmax_table_mass,softmax_table_mass,h]
  norm_num [softmaxProbability,softmaxDenominator,mark]

theorem missing_gain (t : ℕ) : advantage absorb mark 0 (atLow t) (true,true) = 1/2 := by
  rw [advantage,(stationary_consistency absorb (atLow t) mark_range le_rfl zero_lt_one).2]
  norm_num [missing_value,mark]

theorem never_improves :
    Tendsto (fun t => advantage absorb mark 0 (atLow t) (true,true)) atTop (𝓝 (1/2)) := by
  simp only [missing_gain]
  exact tendsto_const_nhds

theorem start_lacks_support : ¬ ∀ s, 0 < (Measure.dirac false).real {s} := by
  intro h
  simpa [measureReal_def] using h true

end Tests.AscentProgressCanary
