import BanditRLProof.OnlineTrainingAverages
import BanditRLProof.OnlineTrainingWeights
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Examples 3.2 and 3.3 for any fixed comparator. Both displayed schedules require positive radius and horizon.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

theorem example_3_2 [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hR : 0 < R)
    (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (labeledHinge z y) (fun _ => 1) ω) 0 p T) (u : E) :
    trainingGap (labeledHinge z y) (fun _ => 1) (fun _ => 1) (1 / (R * Real.sqrt (T : ℝ))) p T u ≤
      R * (‖u‖ ^ 2 + 1) / (2 * Real.sqrt (T : ℝ)) := by
  have tpos : (0 : ℝ) < T := by exact_mod_cast hT
  have spos : 0 < Real.sqrt (T : ℝ) := by positivity
  refine (trajectory_hinge hT z y hy R hz (fun _ => 1) (fun _ _ => zero_lt_one)
    (1 / (R * Real.sqrt (T : ℝ))) (by positivity) p hp u).trans ?_
  simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one]
  apply le_of_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt tpos.le]

theorem example_3_3 [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hR : 0 < R)
    (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1)
      (tapeLoss (labeledHinge z y) (fun t : ℕ => 1 / (R * Real.sqrt ((t : ℝ) + 1))) ω) 0 p T) (u : E) :
    let M := (∑ t ∈ range T, 1 / (R * Real.sqrt ((t : ℝ) + 1)))
    let B := ‖u‖ ^ 2 / (2 * M) + 1 / (2 * M) * (∑ t ∈ range T, 1 / ((t : ℝ) + 1))
    trainingGap (labeledHinge z y) (fun t : ℕ => 1 / (R * Real.sqrt ((t : ℝ) + 1)))
      (fun t : ℕ => 1 / Real.sqrt ((t : ℝ) + 1)) 1 p T u ≤ B ∧
    B ≤ R * (‖u‖ ^ 2 + 1 + Real.log (T : ℝ)) / (4 * Real.sqrt ((T : ℝ) + 1) - 4) := by
  intro M B
  let α := fun t : ℕ => 1 / (R * Real.sqrt ((t : ℝ) + 1))
  let β := fun t : ℕ => 1 / Real.sqrt ((t : ℝ) + 1)
  have pos (t : ℕ) (_ : t < T) : 0 < α t := by unfold α; positivity
  have hM : 0 < M := sum_pos (fun t ht => pos t (mem_range.mp ht))
    (nonempty_range_iff.mpr hT.ne')
  have norm (t : ℕ) : α t = R⁻¹ * β t := by
    unfold α β
    rw [one_div, one_div, mul_inv]
  obtain ⟨henergy,hlog⟩ := reciprocal_energy T hT R hR
  constructor
  · have shifted : trainingGap (labeledHinge z y) α α 1 p T u =
        trainingGap (labeledHinge z y) α β 1 p T u := by
      convert average_scale (labeledHinge z y) α β (R⁻¹) (inv_ne_zero hR.ne') 1 p T u
        using 2
      exact funext norm
    rw [← shifted]
    refine (trajectory_hinge hT z y hy R hz α pos 1 zero_lt_one p hp u).trans ?_
    unfold α B M
    rw [henergy]
    exact le_of_eq (by ring)
  · have mass : (∑ t ∈ range T, 1 / Real.sqrt ((t : ℝ) + 1)) = R * M := by
      unfold M
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      have hp' : 0 < Real.sqrt ((t : ℝ) + 1) := by positivity
      field_simp
    have den : 0 < 4 * Real.sqrt ((T : ℝ) + 1) - 4 := by
      have tpos : (0 : ℝ) < T := by exact_mod_cast hT
      have big : 1 < Real.sqrt ((T : ℝ) + 1) := by
        simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
          (show 1 < (T : ℝ) + 1 by linarith)
      linarith
    have lower : 4 * Real.sqrt ((T : ℝ) + 1) - 4 ≤ 2 * M * R := by
      linarith [root_mass T]
    let H := ∑ t ∈ range T, 1 / ((t : ℝ) + 1)
    have hH : 0 ≤ H := sum_nonneg fun _ _ => by positivity
    have eq : B = (‖u‖ ^ 2 + H) / (2 * M) := by unfold B H; ring
    rw [eq, div_le_div_iff₀ (by positivity) den]
    calc
      _ ≤ (‖u‖ ^ 2 + H) * (2 * M * R) := mul_le_mul_of_nonneg_left lower (by positivity)
      _ ≤ (‖u‖ ^ 2 + (1 + Real.log (T : ℝ))) * (2 * M * R) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hlog) (by positivity)
      _ = _ := by ring

end BanditRL.OnlineTraining
