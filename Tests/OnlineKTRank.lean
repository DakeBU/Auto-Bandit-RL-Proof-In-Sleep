import BanditRLProof.OnlineKTAdvice
open BanditRL.OnlineExperts
noncomputable section
namespace Tests.RankCanary

theorem second_of_four (g : ℕ → Fin 4 → ℝ)
    (hg : ∀ t < 64, ∀ i, |g t i| ≤ 1)
    (σ : Equiv.Perm (Fin 4)) (hs : Monotone (totalLoss g 64 ∘ σ)) :
    rankRegret g (predict (uniformLaw 4) 1 g ktBettor) 64 σ 1 ≤ 51 ∧
      (51 : ℝ) < 2 * 1 * 64 := by
  have hj : (1 : Fin 4).val + 1 = ⌈(1 / 2 : ℝ) * (4:ℝ)⌉₊ := by
    change 2 = _
    symm
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
  have H := (kt_rank_results 1 g 64 (by decide) (by norm_num) (by decide)
    hg (1/2) (by norm_num) (by norm_num)).2.2 σ hs 1 hj
  refine ⟨H.2.2.trans ?_, by norm_num⟩
  norm_num
  have h : Real.log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 512)]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num, by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]⟩

#print axioms second_of_four
end Tests.RankCanary
