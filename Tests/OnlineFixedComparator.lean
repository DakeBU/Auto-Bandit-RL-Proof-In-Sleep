import BanditRLProof.OnlineFixedComparator
import Tests.OnlineDualLosses
import Tests.OnlineAntipodes
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace Tests.OnlineFixedComparatorCanary

open BanditRL.OnlineLower Tests.OnlineDualLossesCanary Tests.OnlineAntipodesCanary

theorem unit_comparator (B : (t : ℕ) → (Fin t → (ℝ → ℝ)) → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ y : ℝ, ‖y‖ = 1 ∧ ∃ loss : ℕ → ℝ → ℝ,
      (∀ t < n, ConvexOn ℝ Set.univ (loss t) ∧ LipschitzWith 1 (loss t)) ∧
      (1/2 : ℝ)*‖y‖*1*Real.sqrt (n:ℝ) ≤
        comparatorRegret loss (fun t => B t (fun i => loss i.val)) y n := by
  simpa only [NNReal.coe_one] using problem_5_1 B 1 (by norm_num) 1 n hn

theorem two_dimensional (B : (t : ℕ) → (Fin t → (EuclideanSpace ℝ (Fin 2) → ℝ)) →
    EuclideanSpace ℝ (Fin 2)) :
    ∃ y : EuclideanSpace ℝ (Fin 2), ‖y‖ = 3 ∧ ∃ loss : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ t < 2, ConvexOn ℝ Set.univ (loss t) ∧ LipschitzWith 0 (loss t)) ∧
      0 ≤ comparatorRegret loss (fun t => B t (fun i => loss i.val)) y 2 := by
  simpa only [NNReal.coe_zero,mul_zero,zero_mul] using
    problem_5_1 B 3 (by norm_num) 0 2 (by norm_num)

theorem nonzero_plane (B : (t : ℕ) → (Fin t → (EuclideanSpace ℝ (Fin 2) → ℝ)) →
    EuclideanSpace ℝ (Fin 2)) :
    ∃ y : EuclideanSpace ℝ (Fin 2), ‖y‖ = 3 ∧ ∃ loss : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ t < 4, ConvexOn ℝ Set.univ (loss t) ∧ LipschitzWith 2 (loss t)) ∧
      6 ≤ comparatorRegret loss (fun t => B t (fun i => loss i.val)) y 4 := by
  obtain ⟨y,hy,f,hf,hg⟩ := problem_5_1 B 3 (by norm_num) 2 4 (by norm_num)
  refine ⟨y,hy,f,hf,?_⟩
  rw [hy] at hg
  norm_num at hg
  exact hg

end Tests.OnlineFixedComparatorCanary
