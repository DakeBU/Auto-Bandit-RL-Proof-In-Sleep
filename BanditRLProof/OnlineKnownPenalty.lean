import BanditRLProof.OnlineConditionalRisk
import BanditRLProof.OnlineSubgradientAbsolute
import Mathlib.Tactic
import Mathlib.Data.Real.Sign

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 117–118, with the absolute value subdifferential on p. 18.
Distinguish a predictable penalty from a loss that can vary after the decision.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem past_conflict {Ω D : Type*} (Z : ℕ → Ω → D) (k : ℕ) (u v : Ω)
    (hp : ∀ i < k, Z i u = Z i v) (hd : Z k u ≠ Z k v) :
    ¬ ∃ R : (Fin k → D) → D, ∀ ω, R (observationPast Z k ω) = Z k ω := by
  rintro ⟨R,hR⟩
  have hh : observationPast Z k u = observationPast Z k v := by
    funext i
    exact hp i.val i.isLt
  exact hd ((hR u).symm.trans ((congrArg R hh).trans (hR v)))

theorem unknown_linear_loss (k : ℕ) :
    let Z : ℕ → Bool → ℝ → ℝ := fun i b x =>
      if i = k then (if b then x else -x) else 0
    ¬ ∃ R : (Fin k → (ℝ → ℝ)) → (ℝ → ℝ), ∀ b, R (observationPast Z k b) = Z k b := by
  intro Z
  apply past_conflict Z k true false
  · intro i hi
    funext x
    simp [Z,ne_of_lt hi]
  · intro h
    have a := congrFun h 1
    norm_num [Z] at a

theorem known_penalty {Ω D X : Type*} (Z : ℕ → Ω → D) (k : ℕ)
    (P : X → ℝ) (R : (Fin k → D) → X → ℝ) :
    let Q := fun (h : Fin k → D) (x : X) => R h x + ((k:ℝ)+1) * P x
    ∀ ω x, Q (observationPast Z k ω) x =
      R (observationPast Z k ω) x + (∑ _i ∈ range k, P x) + P x := by
  intro Q ω x
  simp only [Q, sum_const, card_range, nsmul_eq_mul]
  ring

end BanditRL.OnlineLearning.Leader
