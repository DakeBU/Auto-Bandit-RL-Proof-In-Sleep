import BanditRLProof.MartingaleDifference
import BanditRLProof.OnlineExponentialChord

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.9, printed p. 27, PDF p. 39.
Center the finite martingale at its own initial value. Each bounded step adds the square of the increment bound to the variance proxy.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace BanditRL.OnlineDeviation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem bounded_mgf_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (U X : Ω → ℝ)
    (hu : Measurable[m] U) (c B : ℝ≥0) (hB : 0 < B) (hg : HasSubgaussianMGF U c μ)
    (hi : Integrable X μ) (hc : μ[X | m] =ᵐ[μ] (fun _ => 0))
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ (B : ℝ)) :
    HasSubgaussianMGF (U + X) (c + B^2) μ := by
  have int (t : ℝ) : Integrable (fun ω => Real.exp (t * (U + X) ω)) μ := by
    have cut : ∀ᵐ ω ∂μ, |Real.exp (t * X ω)| ≤ Real.exp (|t| * (B : ℝ)) := by
      filter_upwards [hb] with ω h
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
    have tmp := bounded_multiplier (mΩ := mΩ) μ (fun ω => Real.exp (t * U ω))
      (fun ω => Real.exp (t * X ω)) (hg.integrable_exp_mul t)
      ((hi.aemeasurable.const_mul t).exp.aestronglyMeasurable) _ cut
    simpa only [Pi.add_apply, mul_add, Real.exp_add, Pi.mul_def] using tmp
  refine ⟨int, fun t => ?_⟩
  let W := fun ω => Real.exp (t * U ω)
  let A := Real.cosh (t * B)
  let D := Real.sinh (t * B) / B
  have hw : Integrable W μ := hg.integrable_exp_mul t
  have hwX := bounded_multiplier (mΩ := mΩ) μ W X hw hi.1 _ hb
  have hmW : Measurable[m] W := (hu.const_mul t).exp
  have he := centered_weight (mΩ := mΩ) μ m hm W X hmW hi hwX hc
  have hpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have dom : ∀ᵐ ω ∂μ, Real.exp (t * (U + X) ω) ≤ W ω * A + (W * X) ω * D := by
    filter_upwards [hb] with ω h
    rw [Pi.add_apply, mul_add, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (exp_chord _ _ t hpos h) (Real.exp_pos _).le).trans_eq ?_
    rw [Pi.mul_apply]
    dsimp only [W, A, D]
    ring
  calc
    mgf (U + X) μ t ≤ ∫ ω, W ω * A + (W * X) ω * D ∂μ :=
      integral_mono_ae (int t) ((hw.mul_const A).add (hwX.mul_const D)) dom
    _ = mgf U μ t * A := by
      rw [integral_add (hw.mul_const A) (hwX.mul_const D), integral_mul_const,
        integral_mul_const]
      change (∫ ω, (W * X) ω ∂μ) = 0 at he
      rw [he, zero_mul, add_zero]
      rfl
    _ ≤ Real.exp ((c : ℝ) * t^2 / 2) * Real.exp ((t * B)^2 / 2) :=
      mul_le_mul (hg.mgf_le t) (Real.cosh_le_exp_half_sq _) (Real.cosh_pos _).le
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      push_cast
      congr 1
      ring

theorem prefix_mgf (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℕ} (F : Filtration (Fin (T+1)) mΩ) (Z : Fin (T+1) → Ω → ℝ)
    (hz : Martingale Z F μ) (B : ℝ≥0) (hB : 0 < B)
    (hd : ∀ i : Fin T, ∀ᵐ ω ∂μ, |Z i.succ ω - Z i.castSucc ω| ≤ (B : ℝ))
    (n : ℕ) (hn : n ≤ T) :
    HasSubgaussianMGF (Z ⟨n, Nat.lt_succ_of_le hn⟩ - Z 0) ((n : ℝ≥0) * B^2) μ := by
  induction n with
  | zero =>
    change HasSubgaussianMGF (Z 0 - Z 0) ((0 : ℕ) * (B : ℝ≥0)^2) μ
    simpa only [sub_self, Nat.cast_zero, zero_mul] using
      (HasSubgaussianMGF.zero (μ := μ))
  | succ i ih =>
    let j : Fin T := ⟨i,hn⟩
    have prev : HasSubgaussianMGF (Z j.castSucc - Z 0) ((i : ℝ≥0) * B^2) μ :=
      ih (Nat.le_of_succ_le hn)
    have up : j.castSucc ≤ j.succ := Fin.le_def.mpr (Nat.le_succ _)
    have meas : Measurable[F j.castSucc] (Z j.castSucc - Z 0) :=
      ((hz.stronglyMeasurable _).sub ((hz.stronglyMeasurable 0).mono
        (F.mono (Fin.zero_le _)))).measurable
    have hi := (hz.integrable j.succ).sub (hz.integrable j.castSucc)
    have hc : μ[Z j.succ - Z j.castSucc | F j.castSucc] =ᵐ[μ] (fun _ => 0) := by
      refine (condExp_sub (hz.integrable j.succ) (hz.integrable j.castSucc) (F j.castSucc)).trans ?_
      rw [condExp_of_stronglyMeasurable (F.le _) (hz.stronglyMeasurable _) (hz.integrable _)]
      filter_upwards [hz.condExp_ae_eq up] with ω h
      rw [Pi.sub_apply, h, sub_self]
    have step := bounded_mgf_step μ _ (F.le _) _ _ meas _ B hB prev hi hc (hd j)
    rw [show Z j.castSucc - Z 0 + (Z j.succ - Z j.castSucc) = Z j.succ - Z 0 by abel,
      show (i : ℝ≥0) * B^2 + B^2 = ((i+1 : ℕ) : ℝ≥0) * B^2 by push_cast; ring] at step
    exact step

end BanditRL.OnlineDeviation
