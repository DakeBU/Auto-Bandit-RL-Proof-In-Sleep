import BanditRLProof.RL.SelfPerformance

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.SelfPerformanceCanary

theorem no_value_error (M : Model Unit Unit) (q : Unit → ℕ → Unit × Unit → ℝ)
    (π : Unit → ℕ → Unit → Unit) (b : Bool) (hc : consistent 1 (q ()) (π ()))
    (hz : realizes M 1 (q ())) (hr : modeRank b M () 1 1 q π) :
    predicted 1 (q ()) 0 () = returnAt M 1 (π ()) hc.1 0 () := by
  have h := mode_signed b M () 1 1 q π () hc hr
  rw [Finset.sum_range_one,mode_zero b M () (q := q) (π := π) (z := ()) hc hz 0 Nat.one_pos ()] at h
  exact sub_eq_zero.mp h

theorem absolute_cost (n : ℕ) (E : ℕ → Unit → Unit → ℝ)
    (h : E 0 () () = -1) (h' : E 1 () () = 1) (hn : n = 2) :
    diagonalSum n E () = 2 := by
  rw [hn,diagonalSum,Finset.sum_range_succ,Finset.sum_range_one,h,h']
  norm_num

end Tests.SelfPerformanceCanary
