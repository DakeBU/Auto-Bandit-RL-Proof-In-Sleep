import BanditRLProof.RL.WeightedActionKernel
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Integrate bounded continuation values recursively along a sign path.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def nextValue {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (b : Bool)
    (F : (ℕ → ↥D) → ℝ) (s : ℕ → ↥D) (x : ↥D) : ℝ :=
  BanditRLProof.FixedRegression.signMass (w ⬝ᵥ x.val) b * F (actionCons x s)

theorem next_measurable {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (b : Bool)
    (F : (ℕ → ↥D) → ℝ) (hF : Measurable F) :
    Measurable (Function.uncurry (nextValue w b F)) := by
  have hp : Measurable (fun z : (ℕ → ↥D) × ↥D => w ⬝ᵥ z.2.val) := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_subtype_coe.comp measurable_snd).eval
  have hq := hF.comp (action_cons_measurable.comp (measurable_snd.prodMk measurable_fst))
  cases b
  · exact ((measurable_const.sub hp).div_const _).mul hq
  · exact ((measurable_const.add hp).div_const _).mul hq

theorem next_bound {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) (b : Bool)
    (F : (ℕ → ↥D) → ℝ) (C : ℝ) (hC : ∀ s, |F s| ≤ C)
    (s : ℕ → ↥D) (x : ↥D) : |nextValue w b F s x| ≤ C := by
  have hp := sign_weight_interval _ (hu _ x.property) b
  rw [nextValue,abs_mul,abs_of_pos hp.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (hC _)

theorem next_average_measurable {d : ℕ} {D : Set (Fin d → ℝ)}
    (κ : Kernel (ℕ → ↥D) ↥D) [IsMarkovKernel κ]
    (w : Fin d → ℝ) (b : Bool) (F : (ℕ → ↥D) → ℝ) (hF : Measurable F) :
    Measurable (fun s => ∫ x, nextValue w b F s x ∂κ s) := by
  exact history_kernel_measurable κ _ (next_measurable w b F hF)

theorem next_average_bound {d : ℕ} {D : Set (Fin d → ℝ)}
    (κ : Kernel (ℕ → ↥D) ↥D) [IsMarkovKernel κ]
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) (b : Bool)
    (F : (ℕ → ↥D) → ℝ) (C : ℝ) (hC : ∀ s, |F s| ≤ C) (s : ℕ → ↥D) :
    |∫ x, nextValue w b F s x ∂κ s| ≤ C := by
  exact bounded_kernel_norm κ _ C (next_bound w hu b F C hC) s

end BanditRLProof.RL.AngularLower
