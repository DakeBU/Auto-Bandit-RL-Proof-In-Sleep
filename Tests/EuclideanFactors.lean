import BanditRLProof.RL.EuclideanFactors

open MeasureTheory
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.EuclideanFactorsCanary

theorem floor {F : Type*} {d : ℕ} {E : F → F → ℝ}
    {X W : F → EuclideanSpace ℝ (Fin d)} :
    ¬ factors E X W 0 1 := fun h => one_pos.not_ge h.1

theorem zero_dimension {F : Type*} {E : F → F → ℝ}
    {X W : F → EuclideanSpace ℝ (Fin 0)} {B C : ℝ}
    (hf : factors E X W B C) (f g : F) : E f g = 0 := by
  rw [hf.2.2.2.2,Subsingleton.elim (X f) 0,inner_zero_left]

end Tests.EuclideanFactorsCanary
