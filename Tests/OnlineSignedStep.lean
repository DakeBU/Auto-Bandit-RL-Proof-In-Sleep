import BanditRLProof.OnlineSignedStep

namespace Tests.OnlineSignedStepCanary

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

theorem line_law : normLaw (fun x : ℝ => ‖x‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero, fun a x => norm_smul a x, norm_add_le⟩

theorem square_smooth : Differentiable ℝ (fun x : ℝ => x^2 / 2) := by
  exact (differentiable_id.pow 2).div_const 2

theorem square_divergence (x : ℝ) :
    divergence (fun y : ℝ => y^2 / 2) x 0 = x^2 / 2 := by
  have h : HasDerivAt (fun y : ℝ => y^2 / 2) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2
  rw [divergence, fderiv_eq_smul_deriv, h.deriv]
  simp

theorem square_chord (x : ℝ) (_ : x ∈ Set.univ) (y : ℝ) (_ : y ∈ Set.univ)
    (a : ℝ) (_ : 0 < a) (_ : a < 1) :
    (a • x + (1-a) • y)^2 / 2 ≤ a * (x^2 / 2) + (1-a) * (y^2 / 2) -
      1/2 * a * (1-a) * ‖x-y‖^2 := by
  rw [Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

theorem square_minimum (η g : ℝ) :
    IsMinOn (fun x => divergence (fun y : ℝ => y^2 / 2) x 0 + η * inner ℝ g x)
      Set.univ (-(η*g)) := by
  intro x _
  have pair (r : ℝ) : inner ℝ g r = g*r := RCLike.inner_apply' g r
  simp only [square_divergence, pair, Set.mem_setOf_eq]
  apply sub_nonneg.mp
  convert div_nonneg (sq_nonneg (x+η*g)) (by norm_num : (0:ℝ) ≤ 2) using 1
  ring

theorem negative_variation (v : ℝ) :
    0 ≤ inner ℝ ((-1:ℝ) • (1:ℝ) + gradient (fun y : ℝ => y^2 / 2) 1 -
      gradient (fun y : ℝ => y^2 / 2) 0) (v-1) := by
  have t := signed_update_variation (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ _)
    (square_smooth _) (square_smooth _) (square_minimum (-1) 1) v (Set.mem_univ _)
  norm_num at t ⊢
  exact t

theorem opposite_gap :
    4 ≤ divergence (fun y : ℝ => y^2 / 2) 0 (-2) + divergence (fun y : ℝ => y^2 / 2) (-2) 0 := by
  have t := (symmetric_gap_lower line_law zero_lt_one (convex_univ : Convex ℝ (Set.univ : Set ℝ)) square_chord
    (Set.mem_univ 0) (Set.mem_univ (-2)) (square_smooth _) (square_smooth _)).1
  norm_num at t
  exact t

theorem signed_minimum_distance (η : ℝ) (hη : η < 0) (z : ℝ)
    (hz : IsMinOn (fun x => divergence (fun y : ℝ => y^2 / 2) x 0 + η * inner ℝ (1:ℝ) x)
      Set.univ z) : ‖z‖ ≤ -η := by
  have t := (signed_update_control line_law zero_lt_one (convex_univ : Convex ℝ (Set.univ : Set ℝ)) square_chord
    (Set.mem_univ 0) (Set.mem_univ z) (square_smooth _) (square_smooth _) hz).2.1
  simpa only [sub_zero, abs_of_neg hη, euclidean_dual, norm_one, div_one, mul_one] using t

theorem zero_step (g z : ℝ)
    (hz : IsMinOn (fun x => divergence (fun y : ℝ => y^2 / 2) x 0 + 0 * inner ℝ g x)
      Set.univ z) : z = 0 := by
  have t := (signed_update_control line_law zero_lt_one (convex_univ : Convex ℝ (Set.univ : Set ℝ)) square_chord
    (Set.mem_univ 0) (Set.mem_univ z) (square_smooth _) (square_smooth _) hz).2.1
  simpa using t

theorem doubled_control (hp : normLaw (fun x : ℝ => 2 * ‖x‖)) :
    (1:ℝ)/4 * (2 * ‖(3:ℝ)‖)^2 ≤ (3:ℝ) * 3 := by
  have sc (x : ℝ) (hx : x ∈ Set.univ) (y : ℝ) (hy : y ∈ Set.univ)
      (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      (a • x + (1-a) • y)^2 / 2 ≤ a * (x^2 / 2) + (1-a) * (y^2 / 2) -
        (1/4)/2 * a * (1-a) * (2 * ‖x-y‖)^2 := by
    linarith only [square_chord x hx y hy a ha ha']
  have t := (signed_update_control hp (by norm_num : (0:ℝ) < 1/4) convex_univ sc
    (Set.mem_univ _) (Set.mem_univ _) (square_smooth _) (square_smooth _)
    (square_minimum (-1) 3)).1
  have pair (r : ℝ) : inner ℝ (3:ℝ) r = 3*r := RCLike.inner_apply' (3:ℝ) r
  rw [pair] at t
  simpa only [neg_one_mul, neg_neg, sub_zero, one_mul] using t

end Tests.OnlineSignedStepCanary
