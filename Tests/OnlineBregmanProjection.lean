import BanditRLProof.OnlineBregmanProjection

open BanditRL.OnlineBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineBregmanProjectionCanary

theorem empty_projection :
    bregmanProjection (fun y : ℝ => y^2) ∅ 2 = ∅ := by
  ext z
  simp [bregmanProjection]

theorem single_point (ψ : ℝ → ℝ) (x a : ℝ) :
    bregmanProjection ψ {a} x = {a} := by
  ext z
  constructor
  · exact fun h => h.1
  · rintro (rfl : z = a)
    refine ⟨rfl,?_⟩
    intro y hy
    exact le_of_eq (congrArg (fun v => divergence ψ v x) (Set.mem_singleton_iff.mp hy).symm)

end Tests.OnlineBregmanProjectionCanary
