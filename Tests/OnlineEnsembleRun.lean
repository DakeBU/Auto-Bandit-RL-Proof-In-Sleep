import BanditRLProof.OnlineEnsembleRun
import Tests.OnlineProjectedAdvice

namespace Tests.OnlineEnsembleRunCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open scoped NNReal
open Tests.OnlineProjectedAdviceCanary

local notation "ScalarIndex" => (fun _ : Fin 1 => (1:ℝ))
local notation "LinearRound" => (fun (_ : ℕ) (x : ℝ) => (x : EReal))

theorem linear_unit_support (t : ℕ) (x : ℝ) :
    (1:ℝ) ∈ SourceSubdifferential (LinearRound t) x := by
  intro z
  change (x:EReal) + ↑(inner ℝ (1:ℝ) (z-x)) ≤ ↑z
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,
    show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b]
  linarith

theorem linear_unit_positive : ∀ i, 0 < ScalarIndex i := fun _ => zero_lt_one

theorem linear_unit_min : ∀ i, ScalarIndex 0 ≤ ScalarIndex i := fun _ => le_rfl

theorem linear_unit_run (V : Domain ℝ) :
    ∃ p y g, ensembleRun (fun _ => V) ScalarIndex ScalarIndex 0 (1/6) LinearRound p y g 1 ∧
      ∀ t < 1, g t = 1 :=
  ensemble_exists (fun _ => V) ScalarIndex ScalarIndex 0 (1/6) LinearRound 1
    linear_unit_positive linear_unit_min (fun _ _ => 1) (fun t _ => linear_unit_support t)

theorem unit_probability_end {V : Domain ℝ} {p : ℕ → Fin 1 → ℝ}
    {y : ℕ → Fin 1 → ℝ} {g : ℕ → ℝ}
    (run : ensembleRun (fun _ => V) ScalarIndex ScalarIndex 0 (1/6) LinearRound p y g 1) :
    p 1 0 = 1 := by
  have h := (ensemble_probability run linear_unit_positive linear_unit_min 1 le_rfl).1.2
  simpa using h

theorem unit_one_response {V : Domain ℝ} {p p' : ℕ → Fin 1 → ℝ}
    {y y' : ℕ → Fin 1 → ℝ} {g g' : ℕ → ℝ}
    (h : ensembleRun (fun _ => V) ScalarIndex ScalarIndex 0 (1/6) LinearRound p y g 1)
    (h' : ensembleRun (fun _ => V) ScalarIndex ScalarIndex 0 (1/6) LinearRound p' y' g' 1)
    (he : g 0 = g' 0) : p 1 = p' 1 ∧ y 1 = y' 1 := by
  apply ensemble_prefix h h' linear_unit_positive linear_unit_min le_rfl
  intro s hs _
  have : s = 0 := by omega
  exact this.symm ▸ he

end Tests.OnlineEnsembleRunCanary
