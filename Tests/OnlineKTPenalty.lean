import BanditRLProof.OnlineKTPenalty
open BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRL.OnlineKT
noncomputable section
namespace Tests.PenaltyCanary

theorem absolute_loss :
    let g := fun _ : ℕ => (-1:ℝ)
    let f := fun (_ : ℕ) (z : ℝ) => ((|z-1/4| : ℝ) : EReal)
    (-1:ℝ) ∈ SourceSubdifferential (f 0) 0 ∧
    choices Set.univ (penalty 1 1 g) (tangent g) 1 = {(1/2:ℝ)} ∧
    obj (penalty 1 1 g) f 1 (1/4) < obj (penalty 1 1 g) f 1 (1/2) := by
  intro g f
  refine ⟨?_,?_,?_⟩
  · intro y
    unfold f
    rw [← EReal.coe_add,EReal.coe_le_coe_iff]
    change |(0:ℝ)-1/4| + (y-0)*(-1) ≤ |y-1/4|
    norm_num
    linarith only [neg_le_abs (y-1/4)]
  · have e := representation 1 1 (by norm_num) (by norm_num) g 1 (by simp [g])
    rw [e.2.2]
    norm_num [ktPredict,ktPrefix,ktWealth,g]
  · norm_num [obj,penalty,g,f,ktWealth,ktPrefix,← EReal.coe_add]

end Tests.PenaltyCanary
