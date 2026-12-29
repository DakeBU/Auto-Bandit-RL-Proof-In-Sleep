import BanditRLProof.RL.ActivityFiltration
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Lemma A.7 on p. 190. The unconditional probability exceeds
the random expression on a set of probability one half.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem four_exponents :
    Real.exp (-1/(2*(0+1/3))) < 1/4 ∧ (1:ℝ)/4 < Real.exp (-1/(2*(1+1/3))) := by
  constructor
  · have he : 4 < Real.exp (3/2) := by
      refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2) 4)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [show (-1:ℝ)/(2*(0+1/3)) = -(3/2) by norm_num,Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  · exact lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp _)

theorem four_event (s : Set (Fin 4)) :
    fourLaw.real s = (s.indicator (1 : Fin 4 → ℝ) 0 + s.indicator 1 1 +
      s.indicator 1 2 + s.indicator 1 3)/4 := by
  have hs : MeasurableSet s := s.toFinite.measurableSet
  rw [← integral_indicator_one hs,four_integral]

theorem four_comparison :
  ∃ F : Filtration ℕ (inferInstanceAs (MeasurableSpace (Fin 4))),
    F 0 = MeasurableSpace.comap fourInfo inferInstance ∧ IsProbabilityMeasure fourLaw ∧
    Measurable[F 1] fourStep ∧ Integrable fourStep fourLaw ∧
    (∀ᵐ w ∂fourLaw, |fourStep w| ≤ 1) ∧
    fourLaw[fourStep | F 0] =ᵐ[fourLaw] (fun _ => 0) ∧
    let V := fourLaw[fun w => (fourStep w)^2 | F 0]
    let p := fourLaw.real {w | 1 ≤ fourStep w}
    p = 1/4 ∧ fourLaw.real {w | Real.exp (-1/(2*(V w + 1/3))) < p} = 1/2 := by
  obtain ⟨hp,hx,hb,h0,hv⟩ := four_conditioning
  letI : IsProbabilityMeasure fourLaw := hp
  have hG : MeasurableSpace.comap fourInfo inferInstance ≤
      (inferInstanceAs (MeasurableSpace (Fin 4))) :=
    measurable_iff_comap_le.mp (measurable_of_finite fourInfo)
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) :=
    ⟨fun i => if i = 0 then MeasurableSpace.comap fourInfo inferInstance else inferInstance,
      by
        intro i j hij
        dsimp
        split_ifs <;> first | exact hG | exact le_rfl | omega,
      by
        intro i
        dsimp
        split <;> first | exact hG | exact le_rfl⟩
  refine ⟨F,rfl,hp,
    measurable_of_finite fourStep,hx,Filter.Eventually.of_forall hb,h0,?_⟩
  have he : fourLaw.real {w | 1 ≤ fourStep w} = 1/4 := by
    rw [four_event]
    norm_num [Set.indicator,fourStep,
      show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide]
  refine ⟨he,?_⟩
  let V := fourLaw[fun w => (fourStep w)^2 | F 0]
  have hh : {w | Real.exp (-1/(2*(V w+1/3))) < fourLaw.real {a | 1 ≤ fourStep a}} =ᵐ[fourLaw]
      {w | fourStep w = 0} := by
    filter_upwards [hv] with w hw
    change (Real.exp (-1/(2*(V w+1/3))) < fourLaw.real {a | 1 ≤ fourStep a}) =
      (fourStep w = 0)
    have h : V w = (fourStep w)^2 := hw
    rw [h,he]
    have ht : (fourStep w)^2 = 0 ∨ (fourStep w)^2 = 1 := by
      unfold fourStep
      split_ifs <;> norm_num
    rcases ht with ht|ht
    · simp only [ht,eq_true four_exponents.1,eq_true (sq_eq_zero_iff.mp ht)]
    · rw [ht]
      have hn : fourStep w ≠ 0 := fun h => by simp [h] at ht
      simp only [eq_false (not_lt.mpr four_exponents.2.le),eq_false hn]
  rw [measureReal_congr hh,four_event]
  norm_num [Set.indicator,fourStep,
      show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide]

end BanditRLProof.RL.ScalarConcentration
