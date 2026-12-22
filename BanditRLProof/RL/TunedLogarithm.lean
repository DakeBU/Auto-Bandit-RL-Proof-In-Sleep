import BanditRLProof.RL.RankRounds

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Evaluate the scalar logarithm with the
chosen penalty and bound it both as printed and by four times the log factor.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem log_ten_bound : Real.log 10 ≤ 4 := by
  have he : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  calc
    (10:ℝ) ≤ 2^4 := by norm_num
    _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

theorem tuned_logarithm :
  ∀ (H d : ℕ) (B C ε : ℝ), 0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < ε →
    let T := rankRounds H d B C ε
    let L := rankLog H d B C ε
    let l := rankRidge B C ε
    let y := Real.log (1 + (T:ℝ)*B^2/(d*l))
    y = Real.log (1 + (T:ℝ)/d * rankRatio B C ε) ∧
    y ≤ L + Real.log (24*L) ∧ y ≤ 4*L := by
  intro H d B C ε hh hd hb hc he T L l y
  let R := rankRatio B C ε
  obtain ⟨hr,hL,hl,_⟩ := rank_scale H d B C ε hh hd hb hc he
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hB : 0 < B := zero_lt_one.trans_le hb
  have hd' : 0 < (d:ℝ) := by positivity
  have hy : y = Real.log (1 + (T:ℝ)/d * R) := by
    change Real.log (1 + (T:ℝ)*B^2/(d*(B^2/R))) = _
    congr 2
    field_simp
  have ht : (T:ℝ)/d ≤ 9*H*L := by
    apply (div_le_iff₀ hd').mpr
    exact (rank_rounds H d B C ε hh hd hb hc he).2.2.trans (by unfold L; exact le_of_eq (by ring))
  have hprod : 1 ≤ (H:ℝ)*d*R*L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr hh) (Nat.one_le_cast.mpr hd)) hr) hL
  have hsum : 1 + (T:ℝ)/d * R ≤ 10*((H:ℝ)*d*R)*L := by
    have h1 := mul_le_mul_of_nonneg_right ht hr'.le
    have h2 : 9*(H:ℝ)*L*R ≤ 9*H*L*R*d :=
      le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hd)
    linarith
  have hj : L = 1 + Real.log ((H:ℝ)*d*R) := by
    unfold L rankLog
    rw [show Real.exp 1 * H * d * rankRatio B C ε = Real.exp 1 * ((H:ℝ)*d*R) by
      unfold R; ring,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have hlog := Real.log_le_log (by positivity) hsum
  rw [Real.log_mul (by positivity) hL'.ne',Real.log_mul (by norm_num) (by positivity)] at hlog
  refine ⟨hy,?_,?_⟩
  · rw [hy,Real.log_mul (by norm_num) hL'.ne']
    linarith only [hj,hlog,Real.log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 24)]
  · rw [hy]
    have hl' : 1 ≤ L := hL
    linarith only [hj,hlog,log_ten_bound,Real.log_le_sub_one_of_pos hL',hl']

end BanditRLProof.RL.BellmanRank
