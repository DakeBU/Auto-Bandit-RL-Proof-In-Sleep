import BanditRLProof.OnlineShorterGame

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Compare the logarithmic scales of two asymptotically equal lengths.
-/

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem even_length_ratio :
    Tendsto (fun n : ℕ => (↑(2*(n/2) : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hb : (n:ℝ) ≤ (↑(2*(n/2) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2*(n/2) + 1 by omega)
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast (show 2*(n/2) ≤ n by omega)

theorem prefix_log_ratio (m : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.log (m n) / Real.log n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv := ((h.log one_ne_zero).div_atTop ht).const_add 1
  rw [add_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ), h.eventually (Ioi_mem_nhds zero_lt_one)] with n hn hm
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  change 0 < (m n : ℝ) / n at hm
  have hmn : (0:ℝ) < m n := by
    have := (lt_div_iff₀ hp).mp hm
    simpa only [zero_mul] using this
  rw [Real.log_div hmn.ne' hp.ne', sub_div, div_self hl.ne']
  ring

theorem prefix_scale_ratio (m : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.sqrt ((m n : ℝ)*Real.log (m n)) /
      Real.sqrt ((n : ℝ)*Real.log n)) atTop (𝓝 1) := by
  have v := (h.mul (prefix_log_ratio m h)).sqrt
  rw [one_mul, Real.sqrt_one] at v
  apply v.congr'
  filter_upwards with n
  rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (by
    by_cases hz : m n = 0
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)))]

end BanditRL.OnlineLower
