import BanditRLProof.OnlineLearningRegret
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
import Mathlib.Probability.Martingale.Basic

/-!
Francesco Orabona, arXiv 1912.13213v10, after Theorem 3.10, printed p. 29, PDF p. 41.
The equal-weight mean is feasible in a convex domain. Jensen compares its risk with the mean risk, and a finite sum gives a measurable decision.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineRisk

theorem decision_jensen {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Set E) (F : E → ℝ) (hc : ConvexOn ℝ V F)
    (xs : ℕ → E) (T : ℕ) (hT : 0 < T) (hx : ∀ t < T, xs t ∈ V) :
    let a := (T : ℝ)⁻¹ • ∑ t ∈ range T, xs t
    a ∈ V ∧ F a ≤ (∑ t ∈ range T, F (xs t)) / (T : ℝ) := by
  intro a
  have hw : 0 < ∑ _ ∈ range T, (1 : ℝ) := by simpa using hT
  have hn : ∀ i ∈ range T, 0 ≤ (fun _ : ℕ => (1 : ℝ)) i := fun _ _ => zero_le_one
  have hs : ∀ i ∈ range T, xs i ∈ V := fun i h => hx i (mem_range.mp h)
  have feas := hc.1.centerMass_mem hn hw hs
  have risk := hc.map_centerMass_le (p := xs) hn hw hs
  constructor
  · simpa [a, Finset.centerMass] using feas
  · simpa [a, Finset.centerMass, smul_eq_mul, div_eq_inv_mul] using risk

theorem decision_average {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (V : Set E) (hc : Convex ℝ V)
    (X : ℕ → Ω → V) (T : ℕ) (hT : 0 < T)
    (hx : ∀ t < T, Measurable (X t)) :
    ∃ A : Ω → V, Measurable A ∧ (∀ ω, (A ω : E) = (T : ℝ)⁻¹ • ∑ t ∈ range T, (X t ω : E)) := by
  let Y := fun ω => (T : ℝ)⁻¹ • ∑ t ∈ range T, (X t ω : E)
  have hY (ω) : Y ω ∈ V := by
    have hw : 0 < ∑ _ ∈ range T, (1 : ℝ) := by simpa using hT
    have hn : ∀ i ∈ range T, 0 ≤ (fun _ : ℕ => (1 : ℝ)) i := fun _ _ => zero_le_one
    have hs : ∀ i ∈ range T, (X i ω : E) ∈ V := fun i _ => (X i ω).property
    simpa [Y, Finset.centerMass] using hc.centerMass_mem hn hw hs
  have hm : Measurable Y := by
    apply Measurable.const_smul
    exact Finset.measurable_sum _ (fun i hi => (hx i (mem_range.mp hi)).subtype_val)
  exact ⟨fun ω => ⟨Y ω, hY ω⟩, hm.subtype_mk, fun _ => rfl⟩

end BanditRL.OnlineRisk
