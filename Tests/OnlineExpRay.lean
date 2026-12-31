import BanditRLProof.OnlineExpRay

namespace Tests.OnlineExpRayCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_ray_log_value_zero : rayLogLoss 0 = 0 := by
  rw [ray_log_value le_rfl]
  simp

theorem verify_ray_log_value_one : rayLogLoss 1 = -Real.log 2 := by
  rw [ray_log_value zero_le_one]
  norm_num

theorem verify_ray_log_weight_zero : expWeight 1 (rayLogLoss 0 : EReal) = 1 := by
  rw [ray_log_weight le_rfl,add_zero]

theorem verify_ray_log_weight_one : expWeight 1 (rayLogLoss 1 : EReal) = 2 := by
  rw [ray_log_weight zero_le_one]
  norm_num

theorem verify_ray_log_exp_concave_segment : IsExpConcaveOn (Icc (0:ℝ) 1) 1 (fun x : ℝ => ((rayLogLoss x : ℝ) : EReal)) :=
  exp_concave_subset ray_log_exp_concave (convex_Icc _ _) Icc_subset_Ici_self

theorem verify_ray_log_exp_concave_smaller : IsExpConcaveOn (Ici (0:ℝ)) (1/2) (fun x : ℝ => ((rayLogLoss x : ℝ) : EReal)) :=
  exp_concave_smaller ray_log_exp_concave (by norm_num) (by norm_num)

theorem verify_ray_log_example_unbounded : ∃ (V : Set ℝ) (f : ℝ → ℝ), ¬ BddAbove V ∧
    IsExpConcaveOn V 1 (fun x => (f x : EReal)) := by
  obtain ⟨V,f,_,_,h,_,hf⟩ := ray_log_example
  exact ⟨V,f,h,hf⟩

theorem verify_ray_log_example_variation : ∃ (V : Set ℝ) (f : ℝ → ℝ),
    (∃ x ∈ V, ∃ y ∈ V, f x ≠ f y) ∧
      IsExpConcaveOn V 1 (fun x => (f x : EReal)) := by
  obtain ⟨V,f,_,_,_,h,hf⟩ := ray_log_example
  exact ⟨V,f,h,hf⟩

end Tests.OnlineExpRayCanary
