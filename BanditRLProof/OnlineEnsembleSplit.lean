import BanditRLProof.OnlineEnsembleFeedback

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 90.
Split the cumulative inner product at a fixed trajectory and bound true regret by two sums.
-/

open Finset BanditRL.OnlineConvex
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem ensemble_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d T : ℕ}
    (x : ℕ → E) (y : ℕ → Fin d → E) (g : ℕ → E) (j : Fin d) (u : E) :
    (∑ t ∈ range T, inner ℝ (g t) (x t - u)) =
      (∑ t ∈ range T, inner ℝ (g t) (x t - y t j)) +
      (∑ t ∈ range T, inner ℝ (g t) (y t j - u)) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [inner_sub_right]
  ring

theorem ensemble_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d T : ℕ}
    (p : ℕ → Fin d → ℝ) (y : ℕ → Fin d → E) (g : ℕ → E) (j : Fin d) (u : E) :
    (∑ t ∈ range T, inner ℝ (g t) (ensembleMix (p t) (y t) - u)) =
      (∑ t ∈ range T, ((∑ i, ensembleCharge (g t) (y t) i * p t i) - ensembleCharge (g t) (y t) j)) +
      (∑ t ∈ range T, inner ℝ (g t) (y t j - u)) := by
  rw [ensemble_split (fun t => ensembleMix (p t) (y t)) y g j u, ensemble_controller]

theorem ensemble_transfer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d T : ℕ}
    (p : ℕ → Fin d → ℝ) (y : ℕ → Fin d → E) (g : ℕ → E)
    (f : ℕ → E → EReal) (j : Fin d) (u : E)
    (hf : ∀ t < T, ∀ z, ∃ a : ℝ, f t z = (a : EReal))
    (hg : ∀ t < T, g t ∈ SourceSubdifferential (f t) (ensembleMix (p t) (y t))) :
    (∑ t ∈ range T, ((f t (ensembleMix (p t) (y t))).toReal - (f t u).toReal)) ≤
      (∑ t ∈ range T, ((∑ i, ensembleCharge (g t) (y t) i * p t i) - ensembleCharge (g t) (y t) j)) +
      (∑ t ∈ range T, inner ℝ (g t) (y t j - u)) := by
  exact (ensemble_linear f (fun t => ensembleMix (p t) (y t)) g u hf hg).trans_eq
    (ensemble_identity p y g j u)

end BanditRL.OnlineEnsemble
