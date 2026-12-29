import BanditRLProof.OnlineBoxSamplingRate
import Tests.OnlineBoxSample
import Tests.OnlineBoxEmpirical
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineBoxSamplingRateCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxSampleCanary Tests.OnlineBoxEmpiricalCanary

theorem signed_cap (T : ℕ) :
    Real.sqrt (∑ _t ∈ range T, (-3:ℝ)^2) ≤ 3 * Real.sqrt (T : ℝ) :=
  coordinate_energy_cap (fun _ => -3) T 3 (by norm_num) (by intros; norm_num)

theorem signed_equality :
    Real.sqrt (∑ _t ∈ range 4, (-3:ℝ)^2) = 3 * Real.sqrt (4 : ℝ) := by
  norm_num [Real.sqrt_eq_rpow]

theorem convex_sample (j : Fin 2) : IsConvexExtended (fun z => (cost z j : EReal)) :=
  affine_convex _ _

theorem sample_caps (j : Fin 2) (z : Line) (_ : ∀ i, z i ∈ Icc (l i) (r i))
    (g : Line) (hg : g ∈ SourceSubdifferential (fun w => (cost w j : EReal)) z) (i : Unit) :
    |g i| ≤ 1 := by
  unfold cost at hg
  rw [affine_subdifferential, mem_singleton_iff] at hg
  subst g
  unfold Tests.OnlineBoxSampleCanary.slope pt
  split <;> norm_num

theorem tape_uniform_bound (T : ℕ) (ω : Fin T → Fin 2) :
    boxTapeRegret l r 0 cost ω (pt (-1)) ≤
      Real.sqrt 2 * 2 * Real.sqrt (T:ℝ) := by
  have h := box_tape_bound l r 0 zero_allowed cost supports convex_sample (fun _ => 1)
    (fun _ => zero_le_one) sample_caps ω _ (interval (-1) (by norm_num [Set.mem_Icc]))
  norm_num [l,r] at h ⊢
  exact h

theorem expected_rate (T : ℕ) (ht : 0 < T) :
    boxExpectedGap l r 0 cost T (pt (-1)) ≤ Real.sqrt 2 * 2 / Real.sqrt (T:ℝ) := by
  have h := sample_box_rate l r 0 zero_allowed cost supports cost_measurable convex_sample
    (fun _ => 1) (fun _ => zero_le_one) sample_caps _ (interval (-1) (by norm_num [Set.mem_Icc])) ht
  norm_num [l,r] at h ⊢
  exact h

end Tests.OnlineBoxSamplingRateCanary
