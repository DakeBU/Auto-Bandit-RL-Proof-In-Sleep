import BanditRLProof.OnlineKinkTranslation

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.28, pp. 43–44.
Compute the global infimum in the extended reals and compare every squared supporting slope with the exact gap.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem shifted_floor :
    (⨅ x : ℝ, (shiftedKink x : EReal)) = ((3 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · exact (iInf_le (fun x : ℝ => (shiftedKink x : EReal)) 1).trans
      (by norm_num [shiftedKink])
  · refine le_iInf fun x => EReal.coe_le_coe_iff.mpr ?_
    unfold shiftedKink
    nlinarith [neg_le_abs (x-2),sq_nonneg (x-1)]

theorem shifted_energy (x g : ℝ)
    (hg : g ∈ SourceSubdifferential (fun z => (shiftedKink z : EReal)) x) :
    g^2 ≤ 18 * (shiftedKink x - 3 / 2) := by
  rw [shifted_support] at hg
  unfold shiftedKink
  split_ifs at hg with h h'
  · rw [mem_singleton_iff] at hg
    rw [abs_of_neg (sub_neg.mpr h),hg]
    nlinarith [sq_nonneg (x-1)]
  · subst x
    obtain ⟨hl,hu⟩ := hg
    norm_num
    nlinarith
  · rw [mem_singleton_iff] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)),hg]
    nlinarith [sq_nonneg (x-2)]

end BanditRL.OnlineSmallLoss
