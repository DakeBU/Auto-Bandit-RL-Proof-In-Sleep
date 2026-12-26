import BanditRLProof.OnlineEstimateOrder

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 4.10, pp. 13–14, 19–20 and 37–38.
Certify both numerical upper bounds on the same unit-interval square-loss problem. The common open neighborhood admits Lipschitz constant three.
-/

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem square_open_three (y : ℕ → ℝ) (t : ℕ) (hy : y t ∈ Icc (0:ℝ) 1) :
    SourceLipschitzOn (squareStream y t) (Ioo (-(1/2):ℝ) (3/2)) 3 := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,?_⟩
  intro x hx z hz
  have hb : |(x-y t)+(z-y t)| ≤ (3:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hz.1,hz.2,hy.1,hy.2]
  norm_num only [squareStream,EReal.toReal_coe,Real.norm_eq_abs,NNReal.coe_ofNat]
  rw [sq_sub_sq,abs_mul,sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem two_guarantees (y : ℕ → ℝ) (x₁ : ℝ) (hx : x₁ ∈ Icc (0:ℝ) 1)
    (T : ℕ) (ht : 0 < T) (hy : ∀ t < T, y t ∈ Icc (0:ℝ) 1) (L : ℝ) (hL : 3 ≤ L) :
    squaredBestRegret y (output unitInterval guessSchedule (squareStream y) x₁ observedSlope) T ≤
      logEstimate 2 L T ∧
    squaredBestRegret y (output unitInterval (rootSchedule L) (squareStream y) x₁ observedSlope) T ≤
      rootEstimate 1 L T := by
  let u := empiricalMean y T
  have hu : u ∈ unitInterval.carrier := empiricalMean_mem y T ht hy
  have hc : 0 < L := by linarith
  have hid (η : ℕ → ℝ) :
      squaredBestRegret y (output unitInterval η (squareStream y) x₁ observedSlope) T =
        regret unitInterval η (squareStream y) x₁ observedSlope u T := by
    rw [squaredBestRegret_eq_comparatorRegret _ _ T hy]
    simp only [regret,squareStream,EReal.toReal_coe,Finset.sum_sub_distrib,comparatorRegret,u]
  rw [hid,hid]
  constructor
  · have he : guessSchedule = curvedStep (fun _ => 2) := by
      funext t
      rw [constant_step,guessSchedule,one_div,mul_comm]
    rw [he]
    let l : NNReal := ⟨L,hc.le⟩
    refine corollary_4_8 unitInterval 2 (by norm_num) (squareStream y) x₁ observedSlope T hx
      (fun t _ => square_available y t) (fun t _ => square_modulus y t)
      (square_feedback _ y x₁ T) l ?_ ht u hu
    intro t h
    have hs := square_open_three y t (hy t h)
    refine ⟨_,isOpen_Ioo,?_,hs.1,?_⟩
    · intro x h
      change x ∈ Icc (0:ℝ) 1 at h
      constructor <;> linarith [h.1,h.2]
    · intro x h z hz
      apply (hs.2 x h z hz).trans
      exact mul_le_mul_of_nonneg_right (by simpa [l] using hL) (norm_nonneg _)
  · apply root_regret unitInterval 1 L hc (squareStream y) x₁ observedSlope T ht hx _
      (fun t _ => square_available y t) (square_feedback _ y x₁ T) _ u hu
    · intro x h z hz
      change x ∈ Icc (0:ℝ) 1 at h
      change z ∈ Icc (0:ℝ) 1 at hz
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [h.1,h.2,hz.1,hz.2]
    · intro t h
      rw [observed_square,← BanditRL.OnlineGradientDescent.gradient_square]
      exact (BanditRL.OnlineGradientDescent.gradient_square_bound (y t) _ (hy t h)
        (output_mem unitInterval _ _ _ _ hx t)).trans (by linarith)

end BanditRL.OnlineSubgradientPolicy
