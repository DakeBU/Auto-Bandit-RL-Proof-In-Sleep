import BanditRLProof.OnlineValidationTails

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
Theorem 3.17. A single measurable event protects every empirical minimizer of a fixed nonempty finite class. The sample size is positive and the loss lies in the unit interval.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem validation_radius {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hlt : δ < 1) :
    let ε := 2 * Real.sqrt (2 * Real.log (2 * n / δ) / T)
    0 ≤ ε ∧ 2 * n * Real.exp (-ε^2 * T / 8) = δ := by
  intro ε
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 2 * (n:ℝ) / δ := by positivity
  have hl : 0 ≤ Real.log (2 * (n:ℝ) / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hv : 0 ≤ 2 * Real.log (2 * (n:ℝ) / δ) / T := by positivity
  refine ⟨by unfold ε; positivity, ?_⟩
  have e : -ε^2 * T / 8 = -Real.log (2 * (n:ℝ) / δ) := by
    unfold ε
    rw [mul_pow, Real.sq_sqrt hv]
    field_simp
    ring
  rw [e, Real.exp_neg, Real.exp_log hp, inv_div]
  exact mul_div_cancel₀ _ (by positivity)

theorem theorem_3_17 {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P) (hl : ∀ t < T, P.map (Z t) = ρ)
    (hT : 0 < T)
    (S : Finset V) (sne : S.Nonempty) (δ : ℝ) (hδ : 0 < δ) (hlt : δ < 1) :
    let ε := 2 * Real.sqrt (2 * Real.log (2 * S.card / δ) / T)
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, let a := sampleRisk f (observationPast Z T ω)
               (∃ y ∈ S, ∀ x ∈ S, a y ≤ a x) ∧
                 ∀ y ∈ S, (∀ x ∈ S, a y ≤ a x) →
                   population ρ f y ≤ S.inf' sne (population ρ f) + ε := by
  intro ε
  obtain ⟨he, eq⟩ := validation_radius hT (card_pos.mpr sne) δ hδ hlt
  obtain ⟨hm, tail⟩ := uniform_tail P ρ f hf hb Z hz hi hl hT S ε he
  let B := {ω | ∃ x ∈ S, ε / 2 < |population ρ f x - sampleRisk f (observationPast Z T ω) x|}
  refine ⟨Bᶜ, hm.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hm]
    exact sub_le_sub_left (tail.trans_eq eq) _
  intro ω hw a
  have good (x) (hx : x ∈ S) : |population ρ f x - a x| ≤ ε / 2 :=
    le_of_not_gt fun h => hw ⟨x, hx, h⟩
  simpa only [mul_div_cancel₀ ε (two_ne_zero : (2:ℝ) ≠ 0)] using
    minimizer_transfer S sne (population ρ f) a (ε/2) good

end BanditRL.OnlineRisk
