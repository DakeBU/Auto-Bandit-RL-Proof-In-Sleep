import BanditRLProof.OnlineFixedAbsorb

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 on p. 44, pp. 43–45.
For positive scale choose the smaller of the unconstrained rate and the cap. Treat zero comparator cost separately to keep the rate positive.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace BanditRL.OnlineSmallLoss

def fixedOracle (s L α : ℝ) : ℝ :=
  if L = 0 then 1 / (2 * s) else min (α / Real.sqrt (2 * s * L)) (1 / (2 * s))

theorem oracle_feasible (s L α : ℝ) (hs : 0 < s) (hl : 0 ≤ L) (ha : 0 < α) :
    0 < fixedOracle s L α ∧ fixedOracle s L α * s ≤ 1 / 2 := by
  have hcap : 0 < 1 / (2 * s) := by positivity
  have he : 1 / (2 * s) * s = 1 / 2 := by field_simp
  unfold fixedOracle
  split
  · exact ⟨hcap, he.le⟩
  · rename_i hn
    have hp := lt_of_le_of_ne hl (Ne.symm hn)
    exact ⟨lt_min (by positivity) hcap,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans_eq he⟩

theorem oracle_uncapped (s L α A : ℝ) (hs : 0 < s) (hl : 0 < L) (ha : 0 < α) :
    2 * (α / Real.sqrt (2 * s * L)) * s * L + A / (α / Real.sqrt (2 * s * L)) =
      (A / α + α) * Real.sqrt (2 * s * L) := by
  have hp : 0 < Real.sqrt (2*s*L) := by positivity
  have he := Real.sq_sqrt (by positivity : 0 ≤ 2*s*L)
  field_simp
  nlinarith [congrArg (fun x : ℝ => α^2 * x) he]

theorem oracle_envelope (s L α A : ℝ) (hs : 0 < s) (hl : 0 ≤ L) (ha : 0 < α) :
    2 * fixedOracle s L α * s * L + A / fixedOracle s L α ≤
      max ((A / α + α) * Real.sqrt (2 * s * L)) (2 * s * (A + α^2)) := by
  have cap (h : L ≤ 2 * s * α^2) :
      2 * (1 / (2 * s)) * s * L + A / (1 / (2 * s)) ≤ 2 * s * (A + α^2) := by
    rw [show 2 * (1 / (2 * s)) * s = 1 by field_simp, one_mul, div_div_eq_mul_div, div_one]
    linarith
  unfold fixedOracle
  split
  · subst L
    exact (cap (by positivity)).trans (le_max_right _ _)
  rename_i hne
  have hp := lt_of_le_of_ne hl (Ne.symm hne)
  have hr : 0 < Real.sqrt (2*s*L) := by positivity
  rcases le_total (α / Real.sqrt (2*s*L)) (1 / (2*s)) with h | h
  · rw [min_eq_left h, oracle_uncapped s L α A hs hp ha]
    exact le_max_left _ _
  rw [min_eq_right h]
  apply le_trans _ (le_max_right _ _)
  apply cap
  have hb : Real.sqrt (2*s*L) ≤ 2*s*α := by
    have := (div_le_div_iff₀ (by positivity : 0 < 2*s) hr).mp h
    linarith
  have he := pow_le_pow_left₀ hr.le hb 2
  rw [Real.sq_sqrt (by positivity)] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*s)
  exact he.trans_eq (by ring)

end BanditRL.OnlineSmallLoss
