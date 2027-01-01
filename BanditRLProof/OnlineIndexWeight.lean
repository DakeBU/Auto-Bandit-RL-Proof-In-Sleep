import BanditRLProof.OnlineWeightedPath

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12, pp. 24 and 37–38.
Linear weights start at one. Compute their sum and the step for the scaled feedback. For comparison record the uniform-weight normalized bound.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

def indexWeight (t : ℕ) : ℝ :=
  (t:ℝ)+1

theorem index_positive (t : ℕ) :
    0 < indexWeight t := by
  unfold indexWeight
  positivity

theorem index_mass (T : ℕ) :
    (∑ t ∈ range T, indexWeight t) = (T:ℝ)*((T:ℝ)+1)/2 := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,ih,indexWeight,Nat.cast_succ]
    ring

theorem index_step (μ : ℝ) (t : ℕ) :
    curvedStep (fun i => indexWeight i * μ) t =
      2 / (μ * ((t:ℝ)+1) * ((t:ℝ)+2)) := by
  rw [curvedStep,← Finset.sum_mul,index_mass,Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem uniform_budget (μ G : ℝ) (hm : 0 < μ) (T : ℕ) (ht : 0 < T) :
    ((∑ t ∈ range T, (1 * G)^2 / (∑ _i ∈ range (t+1), 1 * μ)) / 2) /
      (∑ _t ∈ range T, (1:ℝ)) ≤ G^2 * (1 + Real.log T) / (2*μ*T) := by
  have h := harmonic_cost μ G hm T (fun _ => G) (fun _ _ => le_rfl)
  simp only [one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h ⊢
  have hp : 0 < (T:ℝ) := by exact_mod_cast ht
  apply (div_le_div_of_nonneg_right h hp.le).trans
  exact le_of_eq (by ring)

end BanditRL.OnlineTraining
