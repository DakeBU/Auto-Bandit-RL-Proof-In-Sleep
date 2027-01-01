import BanditRLProof.OnlineDoublingFeedback

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-91.
Combine the controller and projected experts to obtain the simultaneous comparator bound.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem doubling_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ} (f : ℕ → E → EReal) (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ 0)
    (x : ℕ → E) (u : E) :
    (∑ t ∈ range T, ((f t (x t)).toReal - (f t u).toReal)) = 0 := by
  apply sum_eq_zero
  intro t ht
  have bound := (hl t (mem_range.mp ht)).2 (x t) (Set.mem_univ _) u (Set.mem_univ _)
  simpa using bound

theorem doubling_rate {T : ℕ} (hT : 0 < T) {a : ℝ}
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1)) :
    0 < Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ)) ∧
      Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ)) ≤ 1/5 := by
  have ha1 : 1 ≤ a := by rw [ha]; exact (grid_log hT).1
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr (zero_lt_one.trans_le ha1)
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [Real.sqrt_nonneg (T:ℝ)]

theorem theorem_6_37 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {T : ℕ} (hT : 0 < T)
    {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L) {a : ℝ}
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1))
    (f : ℕ → E → EReal) (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L)
    {p : ℕ → Fin (gridDepth T + 1) → ℝ} {y : ℕ → Fin (gridDepth T + 1) → E} {g : ℕ → E}
    (run : doublingRun R hR L
      (fun i : Fin (gridDepth T + 1) => gridRadius R i.val / ((L : ℝ) * Real.sqrt (T : ℝ)))
      (Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ))) f p y g T)
    (u : E) (hu : ‖u‖ ≤ R * Real.sqrt (T : ℝ)) :
    (∑ t ∈ range T, ((f t (ensembleMix (p t) (y t))).toReal - (f t u).toReal)) ≤
      max (2 * ‖u‖) R * (L : ℝ) *
        (Real.sqrt (T : ℝ) * (1 + 2 * Real.sqrt (3 + Real.log (Real.sqrt (T : ℝ)))) +
         15 + 5 * Real.log (Real.sqrt (T : ℝ))) := by
  have hr (i : Fin (gridDepth T + 1)) : 0 < gridRadius R i.val := by
    unfold gridRadius
    positivity
  have play := doubling_controller hR hL run (doubling_rate hT ha).1 hl
  apply grid_finish hT hR (NNReal.coe_pos.mpr hL) (fun _ => rfl) run.2.1 ha play hu
  exact fun j hj => ensemble_comparison run hr (fun _ => rfl) hL (fun _ => rfl)
    hl hT (fun _ => rfl) u j hj

theorem doubling_guarantee {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {T : ℕ} (hT : 0 < T)
    {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L) {a : ℝ}
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1))
    (f : ℕ → E → EReal) (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L)
    (hs : ∀ t < T, ∀ x, (SourceSubdifferential (f t) x).Nonempty) :
    ∃ p y g, doublingRun R hR L
      (fun i : Fin (gridDepth T + 1) => gridRadius R i.val / ((L : ℝ) * Real.sqrt (T : ℝ)))
      (Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ))) f p y g T ∧
      (∀ t < T, g t = currentSubgradient (f t) (ensembleMix (p t) (y t))) ∧
      ∀ u : E, ‖u‖ ≤ R * Real.sqrt (T : ℝ) →
      (∑ t ∈ range T, ((f t (ensembleMix (p t) (y t))).toReal - (f t u).toReal)) ≤
      max (2 * ‖u‖) R * (L : ℝ) *
        (Real.sqrt (T : ℝ) * (1 + 2 * Real.sqrt (3 + Real.log (Real.sqrt (T : ℝ)))) +
         15 + 5 * Real.log (Real.sqrt (T : ℝ))) := by
  obtain ⟨p,y,g,run,hg⟩ := algorithm_6_5 hR hL
    (fun i : Fin (gridDepth T + 1) => gridRadius R i.val / ((L:ℝ) * Real.sqrt (T:ℝ)))
    (Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T:ℝ))) f hs
  exact ⟨p,y,g,run,hg,theorem_6_37 hT hR hL ha f hl run⟩

end BanditRL.OnlineEnsemble
