import BanditRLProof.OnlineVectorDescent

/-!
Francesco Orabona, arXiv 1912.13213v10, Algorithm 2.2, Theorem 4.7 and Problem 4.2, pp. 20, 34, 37–38, 49.
Bound regret with the realized squared errors and with a uniform residual bound. Combine the three parts of Problem 4.2 for the existing chooser.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (project)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem vector_square_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (x₁ : E) (hx : x₁ ∈ V.carrier)
    (p : SupportPolicy (E := E)) (T : ℕ)
    (hp : LegalFeedback V guessSchedule (vectorSquare z) x₁ p T) (u : E) (hu : u ∈ V.carrier) :
    regret V guessSchedule (vectorSquare z) x₁ p u T ≤
      ∑ t ∈ range T, ‖output V guessSchedule (vectorSquare z) x₁ p t - z t‖^2 / ((t:ℝ)+1) := by
  have hs : guessSchedule = curvedStep (fun _ => 2) := by
    funext t
    rw [constant_step, guessSchedule, one_div, mul_comm]
  have e := theorem_4_7 V (fun _ => 2) (vectorSquare z) x₁ p T hx
    (fun t _ => vector_square_available V z t) (by norm_num)
    (fun t _ => (vector_square_modulus z t _ V.convex).2)
    (hs ▸ hp) u hu
  rw [← hs, Finset.sum_div] at e
  refine e.trans (le_of_eq (sum_congr rfl ?_))
  intro t ht
  rw [vector_square_slope V z x₁ p T hp t (mem_range.mp ht), norm_smul]
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem vector_square_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (x₁ : E) (hx : x₁ ∈ V.carrier)
    (p : SupportPolicy (E := E)) (T : ℕ)
    (hp : LegalFeedback V guessSchedule (vectorSquare z) x₁ p T)
    (R : ℝ) (hb : ∀ t < T, ‖output V guessSchedule (vectorSquare z) x₁ p t - z t‖ ≤ R)
    (u : E) (hu : u ∈ V.carrier) :
    regret V guessSchedule (vectorSquare z) x₁ p u T ≤ R^2 * (1 + Real.log T) := by
  have hs : guessSchedule = curvedStep (fun _ => 2) := by
    funext t
    rw [constant_step, guessSchedule, one_div, mul_comm]
  have e := bounded_regret V 2 (by norm_num) (vectorSquare z) x₁ p T hx
    (fun t _ => vector_square_available V z t)
    (fun t _ => (vector_square_modulus z t _ V.convex).2)
    (hs ▸ hp) (2*R) (fun t ht => by
      rw [← hs, vector_square_slope V z x₁ p T hp t ht, norm_smul]
      norm_num
      linarith [hb t ht]) u hu
  rw [← hs] at e
  exact e.trans (le_of_eq (by ring))

theorem problem_4_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (x₁ : E) (hx : x₁ ∈ V.carrier) (T : ℕ)
    (u : E) (hu : u ∈ V.carrier) :
    (∀ t, SourceProper (vectorSquare z t) ∧ curvature (vectorSquare z t) V.carrier 2) ∧
    (∀ t < T, output V guessSchedule (vectorSquare z) x₁ canonicalPolicy (t+1) =
      project V (output V guessSchedule (vectorSquare z) x₁ canonicalPolicy t +
        (1 / ((t:ℝ)+1)) • (z t - output V guessSchedule (vectorSquare z) x₁ canonicalPolicy t))) ∧
    regret V guessSchedule (vectorSquare z) x₁ canonicalPolicy u T ≤
      ∑ t ∈ range T, ‖output V guessSchedule (vectorSquare z) x₁ canonicalPolicy t - z t‖^2 / ((t:ℝ)+1) := by
  have h := vector_square_canonical V z x₁ hx T
  exact ⟨fun t => vector_square_modulus z t _ V.convex,
    vector_square_update V z x₁ canonicalPolicy T h,
    vector_square_regret V z x₁ hx canonicalPolicy T h u hu⟩

end BanditRL.OnlineSubgradientPolicy
