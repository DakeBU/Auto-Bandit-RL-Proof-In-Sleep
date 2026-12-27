import BanditRLProof.RL.TableAscent
import BanditRLProof.RL.BarrierTuning
import BanditRLProof.RL.PayingRow
import BanditRLProof.RL.InitialOccupation
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
One paying action gives an exact stationary return for any discount in range. Every comparator has covered state mismatch one.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem paying_value_discount (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P]
    (π : Kernel Unit Bool) [IsMarkovKernel π] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    stateValue P π payingReward γ () = (π ()).real {true} / (1-γ) := by
  obtain ⟨hv,hq⟩ := stationary_consistency P π paying_range hγ hlt
  have hmass : (π ()).real {true} + (π ()).real {false} = 1 := by
    have h := integral_fintype (μ := π ()) (f := fun _ : Bool => (1:ℝ)) Integrable.of_finite
    rw [integral_const, probReal_univ, Fintype.sum_bool] at h
    simpa using h.symm
  have hnext (a : Bool) : (∫ s, stateValue P π payingReward γ s ∂P ((),a)) =
      stateValue P π payingReward γ () := by
    have h : stateValue P π payingReward γ =
        fun _ => stateValue P π payingReward γ () := by funext s; cases s; rfl
    rw [h]
    simp
  specialize hv ()
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool] at hv
  simp only [smul_eq_mul, hq, hnext, payingReward, if_true, Bool.false_eq_true, if_false] at hv
  rw [show (π ()).real {false} = 1 - (π ()).real {true} by linarith] at hv
  apply (eq_div_iff (sub_pos.mpr hlt).ne').mpr
  linarith

theorem paying_return_discount (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (θ : Unit → Bool → ℝ) :
    logitReturn P (Measure.dirac ()) γ payingReward θ =
      softmaxProbability (θ ()) true / (1-γ) := by
  have hu : (Measure.dirac ()).real {()} = 1 := by
    rw [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton ()),ENNReal.toReal_one]
  letI := softmax_table_markov θ
  unfold logitReturn
  rw [initial_objective P _ _ γ hγ hlt _ paying_range]
  simp [hu,primalCost, paying_value_discount P _ γ hγ hlt, softmax_table_mass]

theorem singleton_state_mismatch (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P]
    (σ : Kernel Unit Bool) [IsMarkovKernel σ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    stateMismatch (fun u => (Measure.dirac ()).real {u})
      (visits (planMass P γ (Measure.dirac ()) σ)) = 1 := by
  have hu : (Measure.dirac ()).real {()} = 1 := by
    rw [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton ()),ENNReal.toReal_one]
  have h : visits (planMass P γ (Measure.dirac ()) σ) () = 1 := by
    have hv := (average_flow P σ hγ hlt (Measure.dirac ())).2.1
    rw [Fintype.sum_prod_type] at hv
    simpa only [Fintype.sum_unique,visits] using hv
  simp [stateMismatch, h, hu]

end BanditRLProof.PolicyGradient
