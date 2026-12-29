import BanditRLProof.OnlineSupportIntegral

open MeasureTheory Set Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineSupportIntegralCanary

theorem kink (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    let v := fun t : ℝ => if t < 1/2 then 0 else if t = 1/2 then a else 2
    IntervalIntegrable v volume 0 1 ∧ (∫ t in (0:ℝ)..1, v t) = 1 := by
  intro v
  let u := fun t : ℝ => max 0 (2*t-1)
  have h (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      u s + v s * (t-s) ≤ u t := by
    unfold u v
    split_ifs with h1 h2
    · rw [max_eq_left (by linarith : 2*s-1 ≤ 0),zero_mul,add_zero]
      exact le_max_left _ _
    · rw [h2,show (2:ℝ)*(1/2)-1=0 by norm_num,max_self,zero_add]
      rcases le_total t (1/2) with he | he
      · exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr he)).trans (le_max_left _ _)
      · apply le_trans _ (le_max_right _ _)
        nlinarith
    · rw [max_eq_right (by linarith : 0 ≤ 2*s-1)]
      apply le_trans _ (le_max_right _ _)
      linarith
  obtain ⟨hi,he⟩ := support_integral u v h
  refine ⟨hi,?_⟩
  rw [← he]
  norm_num [u]

theorem negative_slope : (∫ _ in (0:ℝ)..1, (-2:ℝ)) = -2 := by
  have h := (support_integral (fun t => -2*t) (fun _ => -2)
    (by intro s _ t _; linarith)).2
  rw [← h]
  norm_num

end Tests.OnlineSupportIntegralCanary
