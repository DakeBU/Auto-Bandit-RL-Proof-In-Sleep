import BanditRLProof.OnlineRiskEvent
import BanditRLProof.OnlineRiskConversion

/-!
Francesco Orabona, arXiv 1912.13213v10, after Theorem 3.10, printed p. 29, PDF p. 41.
The measurable form of Theorem 3.10 gives a risk guarantee for one averaged decision. The two geometric examples separate convexity of the domain from convexity of the risk.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineRisk

theorem single_decision {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (V : Set E) (F : E → ℝ) (hc : ConvexOn ℝ V F)
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hF : ∀ v : V, F v = population ρ f v)
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P)
    (hl : ∀ t < T, P.map (Z t) = ρ) (X : ℕ → Ω → V)
    (hx : ∀ t < T, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω))
    (hT : 0 < T) (R : V → ℕ → ℝ)
    (hr : ∀ (ω : Ω) (u : V),
      comparatorRegret (fun t v => f v (Z t ω)) (fun t => X t ω) u T ≤ R u T)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hmin : ∃ v : V, ∀ u : V, population ρ f v + R v T / T ≤ population ρ f u + R u T / T) :
    ∃ (v : V) (A : Ω → V), (∀ u : V, population ρ f v + R v T / T ≤ population ρ f u + R u T / T) ∧
      Measurable A ∧ (∀ ω, (A ω : E) = (T : ℝ)⁻¹ • ∑ t ∈ range T, (X t ω : E)) ∧
      Measurable (fun ω => population ρ f (A ω)) ∧
      1 - δ ≤ P.real {ω | population ρ f (A ω) ≤
        population ρ f v + R v T / T + 2 * Real.sqrt (2 * Real.log (2/δ) / T)} := by
  obtain ⟨v, hv, hp⟩ := theorem_3_10 P ρ f hf hb Z hz hi hl X hx hT R hr δ hδ hδ1 hmin
  have hm (t : ℕ) (ht : t < T) : Measurable (X t) := by
    obtain ⟨a, ha, he⟩ := hx t ht
    rw [funext he]
    exact ha.comp (measurable_pi_lambda _ fun j => hz j.val (j.isLt.trans ht))
  obtain ⟨A, ha, havg, _, hprob⟩ := decision_event P ρ V F hc f hf hb hF X T hT hm
    (population ρ f v + R v T / T + 2 * Real.sqrt (2 * Real.log (2/δ) / T))
  exact ⟨v, A, hv, ha, havg, (measurable_risk_at ρ f hf hb A ha).1, hp.trans hprob⟩

theorem midpoint_infeasible :
    let V : Set ℝ := {-1, 1}
    (-1 : ℝ) ∈ V ∧ (1 : ℝ) ∈ V ∧ ((-1 : ℝ) + 1) / 2 ∉ V := by
  norm_num

theorem midpoint_higher_risk :
    let V := Set.Icc (-1 : ℝ) 1
    let F := fun x : ℝ => 1 - x ^ 2
    Convex ℝ V ∧ (∀ x ∈ V, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (-1 : ℝ) ∈ V ∧ (1 : ℝ) ∈ V ∧ (F (-1) + F 1) / 2 < F ((-1 + 1) / 2) := by
  intro V F
  refine ⟨convex_Icc _ _, ?_, by norm_num [V], by norm_num [V], by norm_num [F]⟩
  intro x hx
  have l : -1 ≤ x := hx.1
  have u : x ≤ 1 := hx.2
  exact ⟨by dsimp [F]; nlinarith, by dsimp [F]; nlinarith [sq_nonneg x]⟩

end BanditRL.OnlineRisk
