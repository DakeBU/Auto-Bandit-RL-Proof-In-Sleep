import BanditRLProof.OnlineEvenTail

open BanditRL.OnlineBinomial

namespace Tests.OnlineEvenTailCanary

theorem small_centers :
    Real.sqrt 2/2 < 1 ∧ Real.sqrt 4/2 = 1 ∧ 1 < Real.sqrt 6/2 := by
  refine ⟨?_,?_,?_⟩
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),one_mul,Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),one_mul,Real.lt_sqrt (by norm_num)]
    norm_num

theorem offset_endpoint (m : ℕ) (hm : 1 ≤ m) :
    let n := 2*m
    let D := (m:ℝ) + Real.sqrt ((m:ℝ)^2+n+1) - 1
    (n.choose (m+m) : ℝ) * (((m+m:ℕ):ℝ)/D) = chooseTail n (m+m) :=
  (even_tail m m hm le_rfl).2.2.2.2 rfl

end Tests.OnlineEvenTailCanary
