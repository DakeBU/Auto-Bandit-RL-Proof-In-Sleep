import BanditRLProof.OnlineSignedStakes
import Tests.OnlineFairSign
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace Tests.OnlineSignedStakesCanary

open BanditRL.OnlineBetting Tests.OnlineFairSignCanary

def stake (t : ℕ) (v : Fin t → Bool) : ℝ :=
  if h : 0 < t then signedOutcome (v ⟨0,h⟩) else 1

theorem negative_stake (ω : ℕ → Bool) (h : ω 0 = false) :
    stake 1 (past toss 1 ω) = -1 := by
  simp [stake, past, toss, h, signedOutcome]

theorem future_unknown (x : (t : ℕ) → (Fin t → Bool) → ℝ) :
    ¬ ∀ ω : ℕ → Bool, x 0 (past toss 0 ω) = signedOutcome (toss 0 ω) := by
  intro h
  have p := h (fun _ => true)
  have m := h (fun _ => false)
  rw [empty_history (fun _ => true) (fun _ => false), m] at p
  norm_num [toss, signedOutcome] at p

theorem common_sign (i : ℕ) : fair.real {b | (fun (_ : ℕ) x => x) i b = true} = 1 / 2 := half

theorem clairvoyant_gain (ω : ℕ → Bool) (t : ℕ) :
    signedOutcome (toss t ω) * signedOutcome (toss t ω) = 1 := by
  cases toss t ω <;> norm_num [signedOutcome]

theorem biased_second_step (b : Bool) : netStep (fun (_ : ℕ) x => x) stake 1 b = 1 := by
  cases b <;> norm_num [netStep, stake, past, signedOutcome]

end Tests.OnlineSignedStakesCanary
