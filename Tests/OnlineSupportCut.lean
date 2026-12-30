import BanditRLProof.OnlineSupportCut

namespace Tests.OnlineSupportCutCanary

open Finset BanditRL.OnlineConvex

local notation "RayCost" => (fun z : ℝ => ite (0 ≤ z) (z:EReal) (⊤:EReal))
local notation "AllowedRay" => Set.Ici (0:ℝ)

theorem ray_finite (u : ℝ) (hu : u ∈ AllowedRay) :
    ∃ b : ℝ, RayCost u = (b:EReal) :=
  ⟨u,if_pos (Set.mem_Ici.mp hu)⟩

theorem ray_infinite : RayCost (-1) = ⊤ := by norm_num

theorem ray_slope : (1:ℝ) ∈ SourceSubdifferential RayCost 1 := by
  intro y
  have hreal (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
  by_cases h : 0 ≤ y
  · simp only [if_pos h,if_pos (show (0:ℝ) ≤ 1 by norm_num),hreal,← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith
  · simp [h]

theorem endpoint_comparison : (RayCost 1).toReal - (RayCost 0).toReal ≤
    inner ℝ (1:ℝ) (1-0) :=
  equation_6_1 AllowedRay (ray_finite 1 (by norm_num)) ray_finite ray_slope 0 (by simp)

theorem ray_strict : inner ℝ (1:ℝ) (0-1) < 0 :=
  improvement_cut AllowedRay (ray_finite 1 (by norm_num)) ray_finite ray_slope
    (show (0:ℝ) ∈ {u ∈ AllowedRay | (RayCost u).toReal < (RayCost 1).toReal} by norm_num)

theorem outside_minimum : IsMinOn (fun _ : ℝ => ((0:ℝ):EReal).toReal) AllowedRay (-1) := by
  have h : (0:ℝ) ∈ SourceSubdifferential (fun _ : ℝ => ((0:ℝ):EReal)) (-1) := by
    intro z
    simp
  exact zero_support_min AllowedRay ⟨0,rfl⟩ (fun _ _ => ⟨0,rfl⟩) h

end Tests.OnlineSupportCutCanary
