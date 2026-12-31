import BanditRLProof.OnlineMirrorDisplacement
import Tests.OnlineSignedStep

namespace Tests.OnlineMirrorDisplacementCanary

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex
open Tests.OnlineSignedStepCanary

theorem positive_distance (η : ℝ) (hη : 0 < η) (z : ℝ)
    (hz : IsMinOn (fun x => divergence (fun y : ℝ => y^2 / 2) x 0 + η * inner ℝ (3:ℝ) x)
      Set.univ z) : ‖z‖ ≤ 3*η := by
  have t := positive_update_distance line_law zero_lt_one
    ⟨convex_univ, square_smooth.differentiableOn⟩ square_chord
    ⟨Set.univ_nonempty, convex_univ, isClosed_univ, Set.Subset.rfl⟩
    (u:=0) (z:=z) (by simp) (by simp) hη hz
  rw [euclidean_dual] at t
  norm_num at t ⊢
  linarith only [t]

theorem cap_active :
    inner ℝ (3:ℝ) (0-(-1)) - divergence (fun y : ℝ => y^2 / 2) (-1) 0 ≤ 5/2 := by
  have t := (adjusted_update_charge line_law zero_lt_one (convex_univ : Convex ℝ (Set.univ : Set ℝ)) square_chord
    (Set.mem_univ _) (Set.mem_univ _) (square_smooth _) (square_smooth _) zero_lt_one
    3 (-2) (square_minimum 1 (3 + (-2)))).1
  simp only [euclidean_dual] at t
  norm_num [max_def] at t ⊢
  exact t

theorem cap_equal :
    inner ℝ (3:ℝ) (0-(-3)) - divergence (fun y : ℝ => y^2 / 2) (-3) 0 ≤ 9/2 := by
  have t := (adjusted_update_charge line_law zero_lt_one (convex_univ : Convex ℝ (Set.univ : Set ℝ)) square_chord
    (Set.mem_univ _) (Set.mem_univ _) (square_smooth _) (square_smooth _) zero_lt_one
    3 0 (square_minimum 1 (3+0))).1
  simp only [euclidean_dual] at t
  norm_num [max_def] at t ⊢
  exact t

theorem no_adjustment (e z : ℝ)
    (hz : IsMinOn (fun x => divergence (fun y : ℝ => y^2 / 2) x 0 + 1 * inner ℝ (e + -e) x)
      Set.univ z) :
    inner ℝ e (0-z) - divergence (fun y : ℝ => y^2 / 2) z 0 ≤ 0 := by
  have t := adjusted_update_charge line_law zero_lt_one (convex_univ : Convex ℝ (Set.univ : Set ℝ)) square_chord
    (Set.mem_univ _) (Set.mem_univ _) (square_smooth _) (square_smooth _) zero_lt_one e (-e) hz
  simpa only [euclidean_dual, add_neg_cancel, norm_zero, mul_zero, min_eq_right (norm_nonneg e),
    zero_div, div_one, one_mul] using t.1.trans t.2

theorem printed_sign_failure : ¬ ((-(1:ℝ))^2 ≤ 1 * (-1)) :=
  (signed_scalar_obstruction 1 one_ne_zero).2.2.1

theorem negative_distance_failure : ¬ (|-(-1:ℝ)| ≤ -1) :=
  (signed_scalar_obstruction (-1) (by norm_num)).2.2.2 (by norm_num)

end Tests.OnlineMirrorDisplacementCanary
