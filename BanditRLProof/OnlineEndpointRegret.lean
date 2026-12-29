import BanditRLProof.OnlineSignTape

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Remark 5.2, pp. 50–51.
The larger of two endpoint regrets has mean given by the length of the segment and the absolute walk. Select a single path and one endpoint.
-/

open Finset BanditRL.OnlineBetting BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

theorem sign_linear_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : LinearPolicy (E := E)) (z : E) (L : ℝ) (u : E) (n : ℕ) :
    cubeMean n (fun w => linearCost A (signTape z L w) u n) = 0 := by
  cases n with
  | zero => simp [linearCost,BanditRL.OnlineLearning.comparatorRegret,cubeMean]
  | succ n =>
    let f := fun (i : Fin (n+1)) (w : Fin (n+1) → Bool) =>
      L * (inner ℝ z (linearRun A (signTape z L w) i.val) - inner ℝ z u)
    have hz (i : Fin (n+1)) : cubeMean (n+1)
        (fun w => signedOutcome (w i) * f i w) = 0 := by
      apply cube_prefix_cancels
      intro w w' hp
      unfold f
      rw [sign_run_prior A z L _ i w w' hp]
    have he (w : Fin (n+1) → Bool) :
        linearCost A (signTape z L w) u (n+1) =
          ∑ i : Fin (n+1), signedOutcome (w i) * f i w := by
      unfold linearCost BanditRL.OnlineLearning.comparatorRegret
      rw [← Finset.sum_sub_distrib,← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      unfold f linearLoss
      have hl : signTape z L w i.val = (L * signedOutcome (w i)) • z :=
        dif_pos i.isLt
      dsimp only
      rw [hl,real_inner_smul_left,real_inner_smul_left]
      ring
    simp_rw [he]
    unfold cubeMean
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_eq_zero (fun i _ => hz i)

theorem sign_comparator_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) (L : ℝ) (u : E) (n : ℕ) (w : Fin n → Bool) :
    (∑ t ∈ range n, linearLoss (signTape z L w t) u) = L * walkSum w * inner ℝ z u := by
  rw [← Fin.sum_univ_eq_sum_range,walkSum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearLoss,signTape,dif_pos i.isLt,real_inner_smul_left]

theorem sign_endpoint_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : LinearPolicy (E := E)) (z : E) (L : ℝ) (v u : E) (hz : inner ℝ z (v-u) = ‖v-u‖) (hL : 0 ≤ L) (n : ℕ) (w : Fin n → Bool) :
    max (linearCost A (signTape z L w) v n) (linearCost A (signTape z L w) u n) =
      linearCost A (signTape z L w) ((1/2:ℝ) • (v+u)) n + L * ‖v-u‖ / 2 * |walkSum w| := by
  unfold linearCost BanditRL.OnlineLearning.comparatorRegret
  rw [sign_comparator_loss z L v n w,sign_comparator_loss z L u n w,
    sign_comparator_loss z L ((1/2:ℝ) • (v+u)) n w,real_inner_smul_right,inner_add_right]
  rw [inner_sub_right] at hz
  have he : |L * walkSum w * inner ℝ z v - L * walkSum w * inner ℝ z u| =
      L * ‖v-u‖ * |walkSum w| := by
    rw [← mul_sub,hz,abs_mul,abs_mul,abs_of_nonneg hL,abs_of_nonneg (norm_nonneg _)]
    ring
  rcases le_total (L * walkSum w * inner ℝ z v) (L * walkSum w * inner ℝ z u) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    rw [max_eq_left (sub_le_sub_left h _)]
    linarith only [he]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    rw [max_eq_right (sub_le_sub_left h _)]
    linarith only [he]

theorem sign_endpoint_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : LinearPolicy (E := E)) (z : E) (L : ℝ) (v u : E) (hz : inner ℝ z (v-u) = ‖v-u‖) (hL : 0 ≤ L) (n : ℕ) :
    cubeMean n (fun w => max (linearCost A (signTape z L w) v n) (linearCost A (signTape z L w) u n)) =
      L * ‖v-u‖ / 2 * walkAbs n := by
  simp_rw [sign_endpoint_max A z L v u hz hL n]
  have he := sign_linear_mean A z L ((1/2:ℝ) • (v+u)) n
  unfold walkAbs cubeMean
  unfold cubeMean at he
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_div,he,zero_add,mul_div_assoc]

theorem sign_endpoint_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : LinearPolicy (E := E)) (z : E) (L : ℝ) (v u : E) (hz : inner ℝ z (v-u) = ‖v-u‖) (hL : 0 ≤ L) (n : ℕ) :
    ∃ w : Fin n → Bool, ∃ y ∈ ({v,u} : Set E),
      Real.sqrt 2 * L * ‖v-u‖ * Real.sqrt (n:ℝ) / 4 ≤ linearCost A (signTape z L w) y n := by
  obtain ⟨w,hw⟩ := cube_attains_mean n (fun w =>
    max (linearCost A (signTape z L w) v n) (linearCost A (signTape z L w) u n))
  rw [sign_endpoint_mean A z L v u hz hL n] at hw
  have hs : Real.sqrt 2 * L * ‖v-u‖ * Real.sqrt (n:ℝ) / 4 ≤ L * ‖v-u‖ / 2 * walkAbs n := by
    have hf : Real.sqrt ((n:ℝ)/2) ≤ walkAbs n := walk_equal_weight_lower n
    have he : Real.sqrt ((n:ℝ)/2) = Real.sqrt 2 * Real.sqrt (n:ℝ) / 2 := by
      rw [Real.sqrt_div (by positivity)]
      field_simp
      rw [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [he] at hf
    linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ L * ‖v-u‖ by positivity)]
  rcases le_max_iff.mp (hs.trans hw) with h|h
  · exact ⟨w,v,by simp,h⟩
  · exact ⟨w,u,by simp,h⟩

end BanditRL.OnlineLower
