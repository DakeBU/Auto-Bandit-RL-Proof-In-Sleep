import BanditRLProof.OnlineChooseTail

open BanditRL.OnlineBinomial

namespace Tests.OnlineChooseTailCanary

theorem odd_threshold :
    ((5:ℕ).choose 3 : ℝ) * ((3:ℝ) / (2*3 + tailShift 3 5)) ≤ chooseTail 5 3 := by
  simpa only [Nat.cast_ofNat] using choose_upper_tail 5 3 (by decide) (by decide) (by decide)

theorem singleton_tail (n : ℕ) : chooseTail n n = 1 := by
  simp [chooseTail]

end Tests.OnlineChooseTailCanary
