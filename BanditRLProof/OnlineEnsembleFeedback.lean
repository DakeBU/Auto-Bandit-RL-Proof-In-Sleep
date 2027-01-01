import BanditRLProof.OnlineEnsembleSupport

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 90.
Read the difference between the mixture and a fixed expert as the controller’s regret.
-/

open Finset BanditRL.OnlineConvex
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

def ensembleMix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (p : Fin d → ℝ) (y : Fin d → E) : E := ∑ i, p i • y i

def ensembleCharge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (g : E) (y : Fin d → E) (i : Fin d) : ℝ := inner ℝ g (y i)

theorem ensemble_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (p : Fin d → ℝ) (y : Fin d → E) (g : E) :
    inner ℝ g (ensembleMix p y) = ∑ i, ensembleCharge g y i * p i := by
  rw [ensembleMix, inner_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_comm, ensembleCharge]

theorem ensemble_delta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (p : Fin d → ℝ) (y : Fin d → E) (g : E) (j : Fin d) :
    inner ℝ g (ensembleMix p y - y j) =
      (∑ i, ensembleCharge g y i * p i) - ensembleCharge g y j := by
  rw [inner_sub_right, ensemble_pair, ensembleCharge]

theorem ensemble_controller {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d T : ℕ}
    (p : ℕ → Fin d → ℝ) (y : ℕ → Fin d → E) (g : ℕ → E) (j : Fin d) :
    (∑ t ∈ range T, inner ℝ (g t) (ensembleMix (p t) (y t) - y t j)) =
      (∑ t ∈ range T, ((∑ i, ensembleCharge (g t) (y t) i * p t i) - ensembleCharge (g t) (y t) j)) := by
  exact sum_congr rfl fun t _ => ensemble_delta (p t) (y t) (g t) j

end BanditRL.OnlineEnsemble
