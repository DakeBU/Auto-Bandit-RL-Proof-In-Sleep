import BanditRLProof.RL.PackedTreeBound
open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds BanditRLProof.FiniteHorizonRL
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.PackedTreeBoundCanary

theorem threshold_count : 32 ≤ packedCount 720 := by
  simpa using (packed_count 720 (by decide)).2.1

theorem first_scale (n : ℕ) (h : 2^24 ≤ 40*n*24) : 4096 ≤ n := by
  exact (budget_scale 3456 24 n (by decide) (by decide) h).1

theorem odd_scale (n : ℕ) (h : 2^25 ≤ 40*n*25) : 4096 ≤ n := by
  exact (budget_scale 3600 25 n (by decide) (by decide) h).1

theorem horizon_floor (n : ℕ) (h : 2^24 ≤ 40*n*24) : 4096 ≤ n := by
  exact (budget_scale 3456 3456 n (by decide) (by decide) h).2

end Tests.PackedTreeBoundCanary
