import BanditRLProof.OnlineSquareStep

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open BanditRL.OnlineConvex

namespace Tests.OnlineSquareStepCanary

theorem two_points : divergence (fun z : ℝ => ‖z‖^2/2) 5 2 = 9/2 := by
  rw [half_square_gap]
  norm_num

theorem outside_base :
    {z : ℝ | z ∈ ({0} : Set ℝ) ∧ IsMinOn
      (fun y => (7:ℝ) + inner ℝ (3:ℝ) (y-2) + (1/(2*(1:ℝ))) * ‖2-y‖^2) {0} z} = {0} := by
  rw [(square_step.2 {0} (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton _) 2 3 7 1 one_pos).2.1]
  ext z
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy,Set.mem_singleton_iff.mp h]

end Tests.OnlineSquareStepCanary
