import BanditRLProof.RL.AngularRate
import Tests.BinaryScoreEnergy
import Tests.AngularMoments
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.AngularRateCanary

open BanditRLProof.RL.AngularLower Tests.BinaryScoreEnergyCanary Tests.AngularMomentsCanary

theorem at_initial_time (r J : ℕ → ℝ) (hj : J 0 = 0) :
    3*(2:ℝ)*J 0 ≤ 4*∑ i ∈ range 0, r i :=
  energy_prefix 2 0 r J hj (by simp)

theorem one_round_exact :
    3*(1:ℝ)*1 ≤ 6*1*1*(1/4)+6*1^2*(1/4)+2*0 :=
  alignment_cost 1 1 (1/4) 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem no_observations (r A J : ℕ → ℝ) (hj : J 0 = 0) :
    3*Real.sqrt 0*1*0 ≤ (6*Real.sqrt 0*1 + 8*0)*(∑ i ∈ range 0, r i) := by
  have h := angular_budget 1 0 (by norm_num) r A J (by simp) (by simp) hj (by simp) (by simp)
  push_cast at h
  exact h

theorem odd_dimension :
    (3:ℝ)*Real.sqrt 1/20 ≤ ∑ _i ∈ range 1, (1/4:ℝ) := by
  have h := angular_rate 3 1 1 (by decide) (by decide) (by norm_num)
    (by norm_num) (fun _ => 1/4) (fun _ => 1) (fun _ => 0) (by norm_num)
    (by norm_num) rfl (by norm_num) (by norm_num)
  push_cast at h
  exact h

theorem boundary_dimension (r A J : ℕ → ℝ) (hr : ∀ i < 256, 0 ≤ r i)
    (ha : ∀ i < 256, A i ≤ 4*32*r i) (hj : J 0 = 0)
    (hs : ∀ i < 256, 3*32*(J (i+1)-J i) ≤ 4*r i)
    (hy : ∀ i < 256, 2*Real.sqrt 256*32*(32-2*32*r i) ≤ 256*A i + 32^2*J i) :
    (64:ℝ)*Real.sqrt 256/20 ≤ ∑ i ∈ range 256, r i := by
  have h := angular_rate 64 256 32 (by decide) (by decide) (by norm_num) (by norm_num)
    r A J hr ha hj hs (by push_cast; exact hy)
  push_cast at h
  exact h

theorem dimension_one : ¬ (0:ℝ) < (((1:ℕ)/2:ℕ):ℝ) := by norm_num

end Tests.AngularRateCanary
