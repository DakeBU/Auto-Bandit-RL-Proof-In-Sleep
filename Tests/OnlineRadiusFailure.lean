import BanditRLProof.OnlineRadiusFailure

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open BanditRL.OnlineConvex

namespace Tests.OnlineRadiusFailureCanary

theorem halfline_minimum :
    ¬ Bornology.IsBounded (Set.Ici (0:ℝ)) ∧
    IsMinOn (fun z : ℝ => z) (Set.Ici 0) 0 :=
  ⟨radius_failure.{0}.1,radius_failure.{0}.2.1⟩

theorem zero_radius (g : ℝ)
    (h : IsMinOn (fun y => inner ℝ g (y-0) + (1/(2*(1:ℝ))) * ‖0-y‖^2) Set.univ 0) :
    IsMinOn (fun y => inner ℝ g (y-0)) {y | y ∈ Set.univ ∧ ‖(0:ℝ)-y‖ ≤ 0} 0 := by
  simpa only [sub_self,norm_zero] using actual_radius Set.univ 0 g 0 1 one_pos h

end Tests.OnlineRadiusFailureCanary
