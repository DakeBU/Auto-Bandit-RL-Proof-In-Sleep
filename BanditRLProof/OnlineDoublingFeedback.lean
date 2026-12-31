import BanditRLProof.OnlineDoublingBalls

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-91.
Realize the ensemble with a fixed support rule and prove that predictions use past losses only.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem algorithm_6_5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    (η : Fin (n + 1) → ℝ) (α : ℝ) (f : ℕ → E → EReal)
    (hs : ∀ t < T, ∀ x, (SourceSubdifferential (f t) x).Nonempty) :
    ∃ p y g, doublingRun R hR L η α f p y g T ∧
      ∀ t < T, g t = currentSubgradient (f t) (ensembleMix (p t) (y t)) := by
  obtain ⟨hc,hm⟩ := doubling_min n hR hL
  have ok (t : ℕ) (ht : t < T) (x : E) :
      currentSubgradient (f t) x ∈ SourceSubdifferential (f t) x := by
    rw [currentSubgradient, dif_pos (hs t ht x)]
    exact Classical.choose_spec (hs t ht x)
  exact ensemble_exists (fun i => doublingBall E R hR i.val) η _ 0 α f T hc hm
    (fun t x => currentSubgradient (f t) x) ok

theorem doubling_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    {η : Fin (n + 1) → ℝ} {α : ℝ} {f : ℕ → E → EReal}
    {p : ℕ → Fin (n + 1) → ℝ} {y : ℕ → Fin (n + 1) → E} {g : ℕ → E}
    (run : doublingRun R hR L η α f p y g T)
    {f' : ℕ → E → EReal} {p' : ℕ → Fin (n + 1) → ℝ}
    {y' : ℕ → Fin (n + 1) → E} {g' : ℕ → E}
    (run' : doublingRun R hR L η α f' p' y' g' T)
    (hg : ∀ t < T, g t = currentSubgradient (f t) (ensembleMix (p t) (y t)))
    (hg' : ∀ t < T, g' t = currentSubgradient (f' t) (ensembleMix (p' t) (y' t)))
    {t : ℕ} (ht : t ≤ T) (he : ∀ s < t, f s = f' s) :
    p t = p' t ∧ y t = y' t ∧ ensembleMix (p t) (y t) = ensembleMix (p' t) (y' t) := by
  obtain ⟨hc,hm⟩ := doubling_min n hR hL
  have eq (s : ℕ) (hs : s < t) (e : ensembleMix (p s) (y s) = ensembleMix (p' s) (y' s)) :
      g s = g' s := by
    rw [hg s (hs.trans_le ht), hg' s (hs.trans_le ht), he s hs, e]
  obtain ⟨hp,hy⟩ := ensemble_prefix run run' hc hm ht eq
  exact ⟨hp,hy,by rw [hp,hy]⟩

theorem doubling_controller {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    {η : Fin (n + 1) → ℝ} {α : ℝ} {f : ℕ → E → EReal}
    {p : ℕ → Fin (n + 1) → ℝ} {y : ℕ → Fin (n + 1) → E} {g : ℕ → E}
    (run : doublingRun R hR L η α f p y g T)
    (hα : 0 < α) (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L) :
    scalePlay α (fun i : Fin (n + 1) => (L : ℝ) * gridRadius R i.val)
      (fun t => ensembleCharge (g t) (y t)) p T := by
  have hr (i : Fin (n+1)) : 0 < gridRadius R i.val := by unfold gridRadius; positivity
  exact ensemble_admissible run hr (fun _ => rfl) hL (fun _ => rfl) hl
    (doubling_min n hR hL).2 hα

end BanditRL.OnlineEnsemble
