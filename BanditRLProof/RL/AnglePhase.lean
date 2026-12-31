import BanditRLProof.RL.AngleOptimum
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Read a measurable phase from each coordinate pair.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def pairPhase (x y : ℝ) : ℝ :=
  if 0 ≤ y then Real.arccos x else 2*Real.pi - Real.arccos x

theorem pair_phase_range (x y : ℝ) :
    pairPhase x y ∈ Set.Icc 0 (2*Real.pi) := by
  have h₁ := Real.arccos_le_pi x
  have h₂ := Real.arccos_nonneg x
  unfold pairPhase
  split <;> constructor <;> linarith

theorem pair_phase_cos (a : ℝ) :
    Real.cos (pairPhase (Real.cos a) (Real.sin a)) = Real.cos a := by
  have hc := Real.cos_arccos (Real.neg_one_le_cos a) (Real.cos_le_one a)
  unfold pairPhase
  split
  · exact hc
  · rw [Real.cos_two_pi_sub,hc]

theorem pair_phase_sin (a : ℝ) :
    Real.sin (pairPhase (Real.cos a) (Real.sin a)) = Real.sin a := by
  have hs : Real.sin (Real.arccos (Real.cos a)) = |Real.sin a| := by
    rw [Real.sin_arccos,← Real.sin_sq,Real.sqrt_sq_eq_abs]
  unfold pairPhase
  split
  · rename_i h
    rw [hs,abs_of_nonneg h]
  · rename_i h
    rw [Real.sin_two_pi_sub,hs,abs_of_neg (lt_of_not_ge h),neg_neg]

theorem pair_phase_measurable : Measurable (fun z : ℝ × ℝ => pairPhase z.1 z.2) := by
  have h : Measurable (fun z : ℝ × ℝ => Real.arccos z.1) :=
    Real.continuous_arccos.measurable.comp measurable_fst
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
    h (measurable_const.sub h)

end BanditRLProof.RL.AngularLower
