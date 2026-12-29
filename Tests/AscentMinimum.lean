import BanditRLProof.RL.AscentMinimum
import Tests.GradientSmooth
import Tests.AscentStep
import Mathlib.Tactic

open Finset
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

noncomputable section
namespace Tests.AscentMinimumCanary

open BanditRLProof.PolicyGradient Tests.GradientSmoothCanary Tests.AscentStepCanary

def peakedRun (t : ℕ) : ℝ := if t = 0 then 3 else 0

theorem run_steps (t : ℕ) :
    peakedRun (t+1) = peakedRun t + (1/2:ℝ) • gradient peak (peakedRun t) := by
  rw [half_step]
  simp [peakedRun]

theorem empty_ascent (θ : ℕ → ℝ) :
    1/(2*2:ℝ) * (∑ t ∈ range 0, ‖gradient peak (θ t)‖^2) ≤ peak (θ 0) - peak (θ 0) :=
  ascent_budget (by norm_num) peak_smooth θ 0 (by simp)

theorem energy_cap {T : ℕ} (ht : 0 < T) :
    (∑ t ∈ range T, ‖gradient peak (peakedRun t)‖^2) ≤ 36 := by
  have h := ascent_budget (by norm_num) peak_smooth peakedRun T (fun t _ => run_steps t)
  have f : peak (peakedRun T) = 0 := by simp [peakedRun, ht.ne', peak]
  have i : peak (peakedRun 0) = -9 := by norm_num [peak, peakedRun]
  rw [f, i] at h
  linarith

theorem peak_bounded : BddAbove (Set.range peak) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact neg_nonpos.mpr (sq_nonneg x)

theorem peak_top : sSup (Set.range peak) = 0 := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact neg_nonpos.mpr (sq_nonneg x)
  · exact le_csSup peak_bounded ⟨0,by simp [peak]⟩

theorem run_minimum {T : ℕ} (ht : 0 < T) :
    (range T).inf' (nonempty_range_iff.mpr ht.ne')
      (fun t => ‖gradient peak (peakedRun t)‖^2) ≤ 36 / T := by
  have h := lemma_9_8 (by norm_num) peak_smooth peakedRun T
    (fun t _ => run_steps t) peak_bounded ht
  rw [peak_top, show peak (peakedRun 0) = -9 by norm_num [peakedRun, peak]] at h
  rw [show (2:ℝ)*2*(0 - -9) = 36 by norm_num] at h
  exact h

theorem first_observation :
    (range 1).inf' (by simp) (fun t => ‖gradient peak (peakedRun t)‖^2) = 36 := by
  norm_num [range_one, peak_grad, peakedRun, Real.norm_eq_abs]

theorem second_observation {T : ℕ} (ht : 1 < T) :
    (range T).inf' (nonempty_range_iff.mpr (by omega))
      (fun t => ‖gradient peak (peakedRun t)‖^2) = 0 := by
  apply le_antisymm
  · refine (inf'_le _ (mem_range.mpr ht)).trans ?_
    norm_num [peak_grad, peakedRun]
  · exact le_inf' _ _ (fun _ _ => sq_nonneg _)

end Tests.AscentMinimumCanary
