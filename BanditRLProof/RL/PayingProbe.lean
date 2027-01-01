import BanditRLProof.RL.PayingDiscount

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
Calculate one derivative and prove the coordinate consequence of Euclidean gradient smoothness. Evaluate two finite tables and bound their distance.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def probeLogits (_ : Unit) (b : Bool) : ℝ := if b then Real.log 4 else 0

theorem paying_barrier_coordinate (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (κ : ℝ) (θ : Unit → Bool → ℝ) :
    let p := softmaxProbability (θ ()) true
    tableGradient (barrierObjective (logitReturn P (Measure.dirac ()) γ payingReward) κ) θ () true =
      p * (1-p) / (1-γ) + κ * (1/2-p) := by
  intro p
  have hj : logitReturn P (Measure.dirac ()) γ payingReward =
      fun z => softmaxProbability (z ()) true / (1-γ) :=
    funext (paying_return_discount P γ hγ hlt)
  rw [hj]
  have he := differentiable_pi.mp (differentiable_pi.mp
    (tabular_policy (S := Unit) (A := Bool)) ()) true
  simp_rw [div_eq_mul_inv]
  rw [barrier_gradient _ _ _ ((he θ).mul_const (1-γ)⁻¹)]
  have h := (logit_log_derivative θ () true () true).exp
  simp only [Real.exp_log (softmaxProbability_pos _ _), if_true, zero_smul, add_zero] at h
  unfold tableGradient
  rw [(h.mul_const (1-γ)⁻¹).deriv]
  norm_num [p]

theorem smooth_table_coordinate {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (β : ℝ) (hs : gradientSmooth (tableObjective J) β)
    (x y : S → A → ℝ) (s : S) (a : A) :
    |tableGradient J x s a - tableGradient J y s a| ≤ β * tableMagnitude (x-y) := by
  have h := hs.2 (tableVector x) (tableVector y)
  rw [gradient_table_vector J x (hs.1 _),gradient_table_vector J y (hs.1 _)] at h
  have hv : ∀ u v : S → A → ℝ, tableVector u - tableVector v = tableVector (u-v) :=
    fun _ _ => rfl
  rw [hv,hv,table_vector_norm,table_vector_norm] at h
  exact (table_coordinate_le (tableGradient J x - tableGradient J y) s a).trans h

theorem paying_probe_probabilities :
    softmaxProbability ((0 : Unit → Bool → ℝ) ()) true = 1/2 ∧
      softmaxProbability (probeLogits ()) true = 4/5 := by
  norm_num [softmaxProbability,softmaxDenominator,probeLogits,Fintype.sum_bool,
    Real.exp_log (show (0:ℝ) < 4 by norm_num)]

theorem paying_probe_distance :
    tableMagnitude ((0 : Unit → Bool → ℝ) - probeLogits) ≤ 3 := by
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  simp [tableMagnitude,probeLogits,Real.sqrt_sq_eq_abs,abs_of_nonneg h0]
  linarith

end BanditRLProof.PolicyGradient
