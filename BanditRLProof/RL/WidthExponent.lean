import BanditRLProof.RL.TunedLogarithm
import BanditRLProof.RL.SimultaneousWidths
import BanditRLProof.Exp3ComparatorBernstein

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Estimate the squared width budget
without dropping the factor for the number of iterations.
-/

open BanditRLProof.RL.LinUCB

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem width_exponent :
  ∀ (H d : ℕ) (B C ε : ℝ), 0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < ε →
    let T := rankRounds H d B C ε
    let L := rankLog H d B C ε
    let a := logAverage H d T (rankRidge B C ε) B
    0 ≤ a ∧ a ≤ 1 ∧ Real.exp a - 1 ≤ 2*a ∧
      (T:ℝ) * (Real.exp a - 1) ≤ 8 * (H:ℝ) * d * L := by
  intro H d B C ε hh hd hb hc he T L a
  let y := Real.log (1 + (T:ℝ)*B^2/(d*rankRidge B C ε))
  have hl : 0 < rankRidge B C ε := (rank_scale H d B C ε hh hd hb hc he).2.2.1
  have ht : 0 < T := (rank_rounds H d B C ε hh hd hb hc he).1
  have ht' : 0 < (T:ℝ) := by positivity
  have hy : 0 ≤ y := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have ha : 0 ≤ a := by
    change 0 ≤ H*((d:ℝ)*y)/T
    positivity
  have hea : (T:ℝ)*a = H*((d:ℝ)*y) := mul_div_cancel₀ _ ht'.ne'
  have hay : (T:ℝ)*a ≤ 4*H*d*L := by
    rw [hea]
    have h : y ≤ 4*L := (tuned_logarithm H d B C ε hh hd hb hc he).2.2
    calc
      _ ≤ H*((d:ℝ)*(4*L)) := by gcongr
      _ = _ := by ring
  have ha' : a ≤ 1 := by
    apply le_of_mul_le_mul_left _ ht'
    have h : 8*(H:ℝ)*d*L ≤ T := (rank_rounds H d B C ε hh hd hb hc he).2.1
    linarith
  have hex : Real.exp a - 1 ≤ 2*a := by
    have h := Concentration.exp_le_one_add_self_add_sq_of_abs_le_one
      (show |a| ≤ 1 by rwa [abs_of_nonneg ha])
    nlinarith
  exact ⟨ha,ha',hex,by linarith only [hay,mul_le_mul_of_nonneg_left hex ht'.le]⟩

end BanditRLProof.RL.BellmanRank
