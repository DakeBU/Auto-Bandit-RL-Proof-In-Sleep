import BanditRLProof.RL.GradientTrajectory

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Calculate stationary returns in a single-state process with one paying action.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def payingReward (x : Unit × Bool) : ℝ := if x.2 then 1 else 0

theorem paying_range (x : Unit × Bool) :
    payingReward x ∈ Set.Icc (0:ℝ) 1 := by
  unfold payingReward
  split <;> simp

theorem paying_row_value (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P]
    (π : Kernel Unit Bool) [IsMarkovKernel π] :
    stateValue P π payingReward (1/2) () = 2 * (π ()).real {true} := by
  obtain ⟨hv,hq⟩ := stationary_consistency P π paying_range
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hmass : (π ()).real {true} + (π ()).real {false} = 1 := by
    have h := integral_fintype (μ := π ()) (f := fun _ : Bool => (1:ℝ)) Integrable.of_finite
    rw [integral_const, probReal_univ, Fintype.sum_bool] at h
    simpa using h.symm
  have hnext (a : Bool) : (∫ s, stateValue P π payingReward (1/2) s ∂P ((),a)) =
      stateValue P π payingReward (1/2) () := by
    have h : stateValue P π payingReward (1/2) =
        fun _ => stateValue P π payingReward (1/2) () := by funext s; cases s; rfl
    rw [h]
    simp
  specialize hv ()
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool] at hv
  simp only [smul_eq_mul, hq, hnext, payingReward, if_true, Bool.false_eq_true, if_false] at hv
  rw [show (π ()).real {false} = 1 - (π ()).real {true} by linarith] at hv
  linarith

theorem uniform_paying_value (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P] :
    letI := softmax_table_markov (0 : Unit → Bool → ℝ)
    stateValue P (softmaxTable (0 : Unit → Bool → ℝ)) payingReward (1/2) () = 1 := by
  letI := softmax_table_markov (0 : Unit → Bool → ℝ)
  rw [paying_row_value,softmax_table_mass]
  norm_num [softmaxProbability,softmaxDenominator]

end BanditRLProof.PolicyGradient
