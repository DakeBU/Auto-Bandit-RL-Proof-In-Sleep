import BanditRLProof.OnlinePlayedEnergy
import Tests.OnlineSmallRoot
import Tests.OnlineSmallImplicit
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlinePlayedEnergyCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSmallRootCanary Tests.OnlineSmallImplicitCanary

open Tests.OnlineSelfBoundedCanary

def interval : Domain (E := ℝ) :=
  ⟨Set.Icc 0 1, ⟨0,by simp⟩, isClosed_Icc,convex_Icc 0 1⟩
def twiceLast : SupportPolicy (E := ℝ) := fun t _ h _ => 2*h (Fin.last t)
def losses (_ : ℕ) := sqCost

theorem one_in : (1:ℝ) ∈ interval.carrier := by simp [interval]
theorem zero_in : (0:ℝ) ∈ interval.carrier := by simp [interval]

theorem size_ok (x : ℝ) (hx : x ∈ interval.carrier)
    (y : ℝ) (hy : y ∈ interval.carrier) : ‖x-y‖ ≤ 1 := by
  change 0 ≤ x ∧ x ≤ 1 at hx
  change 0 ≤ y ∧ y ≤ 1 at hy
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem sq_global : IsConvexExtended sqCost := by
  apply (convexExtended_iff_toReal sqCost sq_self.2.1.1).mpr
  obtain ⟨h,hc⟩ := self_chord _ _ _ _ sq_self convex_univ
  rw [Set.eq_univ_of_univ_subset h]
  exact hc

theorem admissible (t : ℕ) :
    SelfBoundedOn (fun z => ‖z‖) (losses t) interval.carrier 2 :=
  self_mono _ _ _ _ sq_self _ (subset_univ _) _ le_rfl

theorem legal (T : ℕ) :
    LegalFeedback interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast T :=
  fun _ _ => sq_support _

theorem first_energy :
    energy interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast 1 = 4 := by
  rw [energy_eq_sum, Finset.sum_range_one]
  change ‖(2:ℝ)*1‖^2 = 4
  norm_num

theorem cap (T : ℕ) :
    energy interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast T ≤
      2*2*(∑ t ∈ range T, (losses t (output interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast t)).toReal) :=
  played_energy interval 1 2 (by norm_num) losses 1 twiceLast one_in T
    (fun _ _ => sq_lower) (fun t _ => admissible t) (legal T)

theorem played (T : ℕ) :
    regret interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast 0 T ≤
      2*1*Real.sqrt (2*(∑ t ∈ range T, (losses t (output interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast t)).toReal)) :=
  implicit_played interval 1 zero_le_one 2 (by norm_num) losses 1 twiceLast one_in T
    (fun _ _ => sq_global) (fun _ _ => sq_lower) (fun t _ => admissible t) (legal T) size_ok 0 zero_in

end Tests.OnlinePlayedEnergyCanary
