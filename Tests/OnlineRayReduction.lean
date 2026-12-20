import BanditRLProof.OnlineRayReduction

open BanditRL.OnlineLearning BanditRL.OnlineExperts
noncomputable section
namespace Tests.ClipCanary

theorem boundary (g : ℝ) :
    raySlope 0 g = g ∧ adjusted 0 g 1 = g ∧ raySlope (-1) 3 = 0 ∧
    raySlope (-1) (-3) = -3 ∧ raySlope 1 3 = 3 := by
  rw [ray_adjusted]
  norm_num [raySlope]

theorem strict (u : ℝ) (hu : 0 < u) :
    comparatorRegret (fun _ x => 3 * x) (fun _ => max (-1) 0) u 1 <
    comparatorRegret (fun _ x => raySlope (-1) 3 * x) (fun _ => -1) u 1 := by
  norm_num [comparatorRegret,raySlope]
  linarith

#print axioms boundary
#print axioms strict
end Tests.ClipCanary
end

open BanditRL.OnlineGradientDescent BanditRL.OnlineExperts
noncomputable section
namespace Tests.BranchCanary

theorem signs :
    branchVector (-1:ℝ) 1 = raySlope (-1) (-1) ∧
    branchVector (1:ℝ) 1 = raySlope (-1) 1 ∧
    branchVector (1:ℝ) 0 = raySlope 0 1 := by
  have innerR (a b : ℝ) : inner ℝ a b = b*a := rfl
  norm_num [branchVector,forwardUnit,innerR,raySlope,smul_eq_mul]

#print axioms signs
end Tests.BranchCanary
end
