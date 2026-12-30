import BanditRLProof.RL.RefinedCounting
import Tests.RefinedEvent

namespace Tests.RefinedCountingCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.RefinedEventCanary

theorem sign_unit (δ : ℝ)
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (hd : 0 < δ) (hu : δ < 1)
    (p : Fin 1 × Fin 1) :
    0 ≤ refinedPrice 1 1 δ x a 0 0 p :=
  refined_price_nonneg 1 1 δ x a (by decide) (by decide) hd hu 0 0 (by decide) p

theorem sign_larger (δ : ℝ)
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (hd : 0 < δ) (hu : δ < 1)
    (p : Fin 3 × Fin 2) :
    0 ≤ refinedPrice 2 4 δ x a 3 1 p :=
  refined_price_nonneg 2 4 δ x a (by decide) (by decide) hd hu 3 1 (by decide) p

theorem charge_square_root :
    8 * (1:ℝ) + 10 * 0 / Real.log 2 ≤ 16 * (1 + 0) :=
  refined_coefficient 1 0 (by norm_num) (by norm_num)

theorem charge_harmonic :
    8 * (0:ℝ) + 10 * 1 / Real.log 2 ≤ 16 * (0 + 1) :=
  refined_coefficient 0 1 (by norm_num) (by norm_num)

theorem path_unit (δ : ℝ)
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (hd : 0 < δ) (hu : δ < 1) :
    (∑ k ∈ range 1, ∑ h ∈ range 1, refinedPrice 1 1 δ x a k h (x k h,a k h)) ≤
      16 * refinedScale 1 1 1 1 δ :=
  refined_path_cost 1 1 δ x a (by decide) (by decide) hd hu

theorem path_larger (δ : ℝ)
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (hd : 0 < δ) (hu : δ < 1) :
    (∑ k ∈ range 4, ∑ h ∈ range 2, refinedPrice 2 4 δ x a k h (x k h,a k h)) ≤
      16 * refinedScale 3 2 2 4 δ :=
  refined_path_cost 2 4 δ x a (by decide) (by decide) hd hu

end Tests.RefinedCountingCanary
