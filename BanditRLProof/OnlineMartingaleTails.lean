import BanditRLProof.OnlineMartingaleMoments

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.9, printed p. 27, PDF p. 39.
The two one-sided tails require a nonnegative threshold and a positive denominator. The zero process rules out arbitrary real thresholds.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace BanditRL.OnlineDeviation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem theorem_3_9 (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℕ} (F : Filtration (Fin (T+1)) mΩ) (Z : Fin (T+1) → Ω → ℝ)
    (hz : Martingale Z F μ) (B : ℝ≥0) (hB : 0 < B)
    (hd : ∀ i : Fin T, ∀ᵐ ω ∂μ, |Z i.succ ω - Z i.castSucc ω| ≤ (B : ℝ))
    (hT : 0 < T) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ Z (Fin.last T) ω - Z 0 ω} ≤
      Real.exp (-ε^2 / (2 * (B : ℝ)^2 * T)) ∧
    μ.real {ω | ε ≤ Z 0 ω - Z (Fin.last T) ω} ≤
      Real.exp (-ε^2 / (2 * (B : ℝ)^2 * T)) := by
  have hg : HasSubgaussianMGF (Z (Fin.last T) - Z 0) ((T : ℝ≥0) * B^2) μ :=
    prefix_mgf μ F Z hz B hB hd T le_rfl
  have hp : (0 : ℝ) < T := by exact_mod_cast hT
  have he : 2 * (((T : ℝ≥0) * B^2 : ℝ≥0) : ℝ) = 2 * (B : ℝ)^2 * T := by
    push_cast
    ring
  have up := hg.measure_ge_le hε
  have down := hg.neg.measure_ge_le hε
  rw [he] at up down
  rw [neg_sub] at down
  exact ⟨up, down⟩

theorem zero_differences (μ : Measure Ω) {T : ℕ} (Z : Fin (T+1) → Ω → ℝ)
    (hd : ∀ i : Fin T, ∀ᵐ ω ∂μ, |Z i.succ ω - Z i.castSucc ω| ≤ 0) :
    Z (Fin.last T) =ᵐ[μ] Z 0 := by
  have h (n : ℕ) (hn : n ≤ T) : Z ⟨n, Nat.lt_succ_of_le hn⟩ =ᵐ[μ] Z 0 := by
    induction n with
    | zero => exact Filter.EventuallyEq.rfl
    | succ i ih =>
      let j : Fin T := ⟨i, hn⟩
      refine Filter.EventuallyEq.trans (g := Z j.castSucc) ?_ (ih (Nat.le_of_succ_le hn))
      filter_upwards [hd j] with ω hh
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  exact h T le_rfl

theorem negative_threshold (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration (Fin 2) mΩ) :
    let Z := fun _ : Fin 2 => fun _ : Ω => (0 : ℝ)
    Martingale Z F μ ∧ (∀ i : Fin 1, ∀ᵐ ω ∂μ, |Z i.succ ω - Z i.castSucc ω| ≤ 1) ∧
      Real.exp (-(-1 : ℝ)^2 / (2 * 1^2 * 1)) <
        μ.real {ω | (-1 : ℝ) ≤ Z (Fin.last 1) ω - Z 0 ω} := by
  intro Z
  refine ⟨martingale_const F μ 0, fun i => Filter.Eventually.of_forall fun ω => ?_, ?_⟩
  · simp [Z]
  · have full : {ω | (-1 : ℝ) ≤ Z (Fin.last 1) ω - Z 0 ω} = Set.univ := by
      ext ω
      norm_num [Z]
    rw [full, probReal_univ, Real.exp_lt_one_iff]
    norm_num

end BanditRL.OnlineDeviation
