import BanditRLProof.OnlineRiskConversion
import BanditRLProof.OnlineIndependentWinner
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 27–29 and 31–32, PDF pp. 39–41 and 43–44.
Strict-prefix online predictors are measurable. Theorem 3.10 controls their mean population risk on a measurable training event at a fixed minimizer of penalized risk.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem training_outputs_measurable {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
    {n : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < n, Measurable (Z t))
    (X : ℕ → Ω → V)
    (hx : ∀ t < n, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω)) (i : Fin n) :
    Measurable (X i.val) := by
  obtain ⟨a,ha,h⟩ := hx i.val i.isLt
  rw [show X i.val = a ∘ observationPast Z i.val from funext h]
  exact ha.comp (measurable_pi_lambda _ fun j => hz j.val (lt_trans j.isLt i.isLt))

theorem training_average_measurable {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    {n : ℕ} (X : ℕ → Ω → V) (hx : ∀ i : Fin n, Measurable (X i.val)) :
    Measurable (fun ω => (∑ t ∈ range n, population ρ f (X t ω)) / (n : ℝ)) := by
  have hL : Measurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right.measurable
  refine (Finset.measurable_fun_sum _ (fun t ht => ?_)).div_const _
  exact hL.comp (hx ⟨t,mem_range.mp ht⟩)

theorem training_average_event {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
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
      MeasurableSet {ω | (∑ t ∈ range n, population ρ f (X t ω)) / (n : ℝ) ≤
      population ρ f v + R v n / n + 2 * Real.sqrt (2 * Real.log (2/δ) / n)} ∧
      1 - δ ≤ P.real {ω | (∑ t ∈ range n, population ρ f (X t ω)) / (n : ℝ) ≤
      population ρ f v + R v n / n + 2 * Real.sqrt (2 * Real.log (2/δ) / n)} := by
  obtain ⟨v,hv,hp⟩ := theorem_3_10 P ρ f hf hb Z hz hi hl X hx (NeZero.pos n) R hr δ hd hlt hmin
  have hm := training_average_measurable ρ f hf X (training_outputs_measurable Z hz X hx)
  exact ⟨v,hv,measurableSet_le hm measurable_const,hp⟩

end BanditRL.OnlineRisk
