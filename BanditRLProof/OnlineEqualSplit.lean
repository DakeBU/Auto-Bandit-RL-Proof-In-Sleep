import BanditRLProof.OnlineSplitEvents

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 27–29 and 31–32, PDF pp. 39–41 and 43–44.
Combine equal training and validation halves of positive size. The comparison holds for every validation minimizer with the radius and confidence from the application after Theorem 3.17.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem half_sample_radii (n : ℕ) [NeZero n] (δ : ℝ) (hd : 0 < δ) :
    2 * Real.sqrt (2 * Real.log (2/δ) / n) +
      2 * Real.sqrt (2 * Real.log (2*n/δ) / n) ≤
      8 * Real.sqrt (Real.log (2*n/δ) / (2*n)) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hl := Real.log_le_log (show 0 < 2/δ by positivity)
    (div_le_div_of_nonneg_right (show (2:ℝ) ≤ 2*n by linarith) hd.le)
  have hs := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2 by norm_num)) (Nat.cast_nonneg n))
  have he : Real.sqrt (2 * Real.log (2*n/δ) / n) =
      2 * Real.sqrt (Real.log (2*n/δ) / (2*n)) := by
    rw [show 2 * Real.log (2*n/δ) / n = 4 * (Real.log (2*n/δ) / (2*n)) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  linarith only [hs,he]

theorem equal_split_bound (n : ℕ) [NeZero n] (δ : ℝ) (hd : 0 < δ)
    (a : ℕ → ℝ) (y F R : ℝ)
    (hu : (∑ i ∈ range n, a i) / (n:ℝ) ≤ F + R/n + 2 * Real.sqrt (2 * Real.log (2/δ) / n))
    (hv : ∀ i : Fin n, y ≤ a i.val + 2 * Real.sqrt (2 * Real.log (2*n/δ) / n)) :
    y ≤ F + 2 * R / (2*n) + 8 * Real.sqrt (Real.log (2*n/δ) / (2*n)) := by
  have hr : 2 * R / (2*n) = R / n := by ring
  rw [hr]
  linarith only [hu,compare_with_mean n a y _ hv,half_sample_radii n δ hd]

theorem split_all_winners {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0:ℝ) 1) (n : ℕ) [NeZero n]
    (Z : ℕ → Ω → D) (hz : ∀ t < n, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin n => Z i.val) P) (hl : ∀ t < n, P.map (Z t) = ρ)
    (X : ℕ → Ω → V)
    (hx : ∀ t < n, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω))
    (R : V → ℕ → ℝ)
    (hr : ∀ (ω : Ω) (u : V),
      comparatorRegret (fun t v => f v (Z t ω)) (fun t => X t ω) u n ≤ R u n)
    (δ : ℝ) (hd : 0 < δ) (hlt : δ < 1)
    (hmin : ∃ v : V, ∀ u : V, population ρ f v + R v n / n ≤ population ρ f u + R u n / n) :
    ∃ v : V, (∀ u : V, population ρ f v + R v n / n ≤ population ρ f u + R u n / n) ∧
      ∃ E : Set (Ω × (Fin n → D)), MeasurableSet E ∧ 1 - 2 * δ ≤ (P.prod (Measure.pi (fun _ : Fin n => ρ))).real E ∧
        ∀ p ∈ E, ∀ i : Fin n, (∀ j : Fin n, sampleRisk f p.2 (X i.val p.1) ≤ sampleRisk f p.2 (X j.val p.1)) →
          population ρ f (X i.val p.1) ≤ population ρ f v + 2 * R v n / (2*n) +
          8 * Real.sqrt (Real.log (2*n/δ) / (2*n)) := by
  obtain ⟨v,hv,ha,hu⟩ := training_average_event P ρ f hf hb n Z hz hi hl X hx R hr δ hd hlt hmin
  have hval := independent_validation P ρ f hf hb (fun i : Fin n => X i.val)
    (training_outputs_measurable Z hz X hx) n (NeZero.pos n) δ hd hlt
  simp only [Fintype.card_fin] at hval
  obtain ⟨hm,hp⟩ := two_success_events P _ _ _ ha hval.1 δ hu hval.2
  refine ⟨v,hv,_,hm,hp,?_⟩
  intro p h i hwin
  exact equal_split_bound n δ hd (fun j => population ρ f (X j p.1)) _ _ _ h.1 (h.2 i hwin)

end BanditRL.OnlineRisk
