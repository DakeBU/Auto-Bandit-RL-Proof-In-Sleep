import BanditRLProof.RL.RLIndexBounds
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLIndexBoundsCanary

theorem all_optimal {K : ℕ} (T : ℕ) (δ c : ℝ) :
    gapCharge (K := K) T δ (fun _ => c) = 0 := by
  apply sum_eq_zero
  intro a ha
  have hg := (mem_filter.mp ha).2
  letI : Nonempty (Fin K) := ⟨a⟩
  have h0 : (⨆ _ : Fin K, c) = c := ciSup_const
  rw [realMeanGap, h0, sub_self] at hg
  exact False.elim (lt_irrefl _ hg)

theorem zero_log {K : ℕ} {T : ℕ} {δ : ℝ} (μ : Fin K → ℝ) (x : ActionTrace (Fin K))
    (ht : K ≤ T) (hz : logBudget K T δ = 0) (hx : chargedPath T δ μ x)
    (a : Fin K) (ha : 0 < realMeanGap μ a) : pullCount x a T = 1 := by
  have h := pulls_bound μ x ht hz.ge hx a ha
  simp only [hz, mul_zero, zero_div, add_zero] at h
  refine le_antisymm (by exact_mod_cast h) ?_
  simpa only [initial_count x hx.1 a] using pullCount_mono x a ht

theorem first_only {K : ℕ} (μ : Fin K → ℝ) (x : ActionTrace (Fin K))
    (hx : ∀ a : Fin K, x a.val = a) (δ : ℝ) : chargedPath K δ μ x :=
  ⟨hx, fun _ h1 h2 => False.elim (not_lt.mpr h1 h2)⟩

end Tests.RLIndexBoundsCanary
