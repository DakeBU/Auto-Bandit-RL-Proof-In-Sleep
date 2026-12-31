import BanditRLProof.OnlineHintPath
import Tests.OnlineSignedStep

namespace Tests.OnlineHintPathCanary

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset
open BanditRL.OnlineConvex

open Tests.OnlineSignedStepCanary

local notation "Fq" => (fun x : ℝ => x ^ 2 / 2)
local notation "RayX" => (fun t : ℕ => ite (t = 1) (-4:ℝ) (0))
local notation "RayG" => (fun t : ℕ => ite (t = 0) (1:ℝ) (-1))
local notation "RayB" => (fun t : ℕ => ite (t = 1) (3:ℝ) (0))
local notation "RayL" => (fun (t : ℕ) (x : ℝ) => RayG t * x)

theorem line_model :
    mirrorModel (fun x : ℝ => ‖x‖) Fq Set.univ Set.univ 1 := by
  refine ⟨⟨(strong_gap line_law Fq Set.univ 1 zero_lt_one convex_univ square_chord).1,
    square_smooth.differentiableOn, Set.univ_nonempty, isClosed_univ, convex_univ,
    Set.Subset.rfl, Or.inr (by simp)⟩, line_law, zero_lt_one, ?_, square_chord⟩
  intro r
  have eq : {x | restrictedPenalty Set.univ Fq x ≤ (r : EReal)} = {x | Fq x ≤ r} := by
    ext x
    rw [Set.mem_setOf_eq, restricted_eq _ _ (Set.mem_univ x), EReal.coe_le_coe_iff]
    rfl
  rw [eq]
  exact isClosed_le square_smooth.continuous continuous_const

theorem euclidean_gap (x y : ℝ) : divergence Fq x y = (x-y)^2 / 2 := by
  have h : HasDerivAt Fq y y := by
    convert ((hasDerivAt_id' y).pow 2).div_const 2 using 1
    ring
  rw [divergence, fderiv_eq_smul_deriv, h.deriv, smul_eq_mul]
  ring

theorem real_pair (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y

theorem signed_choice : (3:ℝ) ∈ mirrorCandidates Fq Set.univ 1 ((-1:ℝ) • (3:ℝ)) 0 := by
  apply (scaled_linear_choice Fq Set.univ 0 3 3 (-1)).mp
  exact ⟨Set.mem_univ _, by simpa only [neg_one_mul, neg_neg] using square_minimum (-1) 3⟩

theorem arbitrary_horizon (η g : ℕ → ℝ) (T : ℕ) :
    ∃ x, hintedPath Fq Set.univ 0 η g (fun _ => 0) x T :=
  hinted_path_exists line_model (by simp) η g _ T rfl rfl

theorem line_update (x η g : ℝ) :
    IsMinOn (fun y => divergence Fq y x + η * inner ℝ g y) Set.univ (x-η*g) := by
  intro y _
  simp only [Set.mem_setOf_eq, euclidean_gap, real_pair]
  linarith only [sq_nonneg (y-x+η*g)]

theorem two_steps :
    hintedPath Fq Set.univ 0 (fun _ => 1) RayG RayB RayX 2 := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro i hi
  refine ⟨Set.mem_univ _, ?_⟩
  interval_cases i
  · have q := line_update 0 1 (1 - 0 + 3)
    norm_num at q ⊢
    exact q
  · have q := line_update (-4) 1 (-1 - 3 + 0)
    norm_num at q ⊢
    exact q

theorem final_point : RayX 2 ∈ (Set.univ : Set ℝ) ∩ interior Set.univ :=
  hinted_path_interior line_model (by simp) two_steps 2 le_rfl

theorem first_unchanged (η g b x : ℕ → ℝ) (h : hintedPath Fq Set.univ 0 η g b x 2)
    (rate : η 0 = 1) (feedback : g 0 = 1) (hint : b 1 = 3) : x 1 = -4 := by
  have q := hinted_path_prefix line_model (by simp) h two_steps (t:=1) (by norm_num)
    (by intro i hi; interval_cases i; exact rate)
    (by intro i hi; interval_cases i; simpa using feedback)
    (by intro i hi; interval_cases i; simpa using h.2.1; simpa using hint)
  simpa using q

end Tests.OnlineHintPathCanary
