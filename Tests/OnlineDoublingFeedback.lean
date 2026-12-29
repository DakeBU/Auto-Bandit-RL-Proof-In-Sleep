import BanditRLProof.OnlineDoublingFeedback
import Tests.OnlineDoublingBalls

namespace Tests.OnlineDoublingFeedbackCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal
open Tests.OnlineDoublingBallsCanary

local notation "LineLoss" => (fun (_ : ℕ) (x : ℝ) => (x : EReal))
local notation "PairStep" => (fun _ : Fin 2 => (1:ℝ))

theorem line_support (t : ℕ) (x : ℝ) : (SourceSubdifferential (LineLoss t) x).Nonempty := by
  refine ⟨1,?_⟩
  intro z
  change (x:EReal) + ↑(inner ℝ (1:ℝ) (z-x)) ≤ ↑z
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,
    show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b]
  linarith

theorem line_lipschitz (t : ℕ) : SourceLipschitzOn (LineLoss t) Set.univ 1 := by
  refine ⟨fun x _ => ⟨x,rfl⟩,?_⟩
  intro x _ y _
  simp [Real.norm_eq_abs]

theorem line_pair_run (T : ℕ) :
    ∃ p y g, doublingRun 1 zero_lt_one 1 PairStep (1/6) LineLoss p y g T ∧
      ∀ t < T, g t = currentSubgradient (LineLoss t) (ensembleMix (p t) (y t)) :=
  algorithm_6_5 zero_lt_one zero_lt_one PairStep (1/6) LineLoss (fun t _ => line_support t)

theorem same_first_action {p p' y y' : ℕ → Fin 2 → ℝ} {g g' : ℕ → ℝ}
    (h : doublingRun 1 zero_lt_one 1 PairStep (1/6) LineLoss p y g 1)
    (h' : doublingRun 1 zero_lt_one 1 PairStep (1/6) LineLoss p' y' g' 1)
    (hs : ∀ t < 1, g t = currentSubgradient (LineLoss t) (ensembleMix (p t) (y t)))
    (hs' : ∀ t < 1, g' t = currentSubgradient (LineLoss t) (ensembleMix (p' t) (y' t))) :
    y 1 = y' 1 :=
  (doubling_prefix _ zero_lt_one h h' hs hs' le_rfl (fun _ _ => rfl)).2.1

theorem legal_line_fees {p y : ℕ → Fin 2 → ℝ} {g : ℕ → ℝ}
    (h : doublingRun 1 zero_lt_one 1 PairStep (1/6) LineLoss p y g 1) :
    scalePlay (1/6) (fun i : Fin 2 => (1:ℝ) * gridRadius 1 i.val)
      (fun t => ensembleCharge (g t) (y t)) p 1 := by
  simpa using doubling_controller _ zero_lt_one h (by norm_num) (fun t _ => line_lipschitz t)

theorem charge_before_update {p y : ℕ → Fin 2 → ℝ} {g : ℕ → ℝ}
    (h : doublingRun 1 zero_lt_one 1 PairStep (1/6) LineLoss p y g 1) (i : Fin 2) :
    ensembleCharge (g 0) (y 0) i = 0 := by
  have hz : y 0 i = 0 := (h.1 i).1
  simp [ensembleCharge,hz]

end Tests.OnlineDoublingFeedbackCanary
