import BanditRLProof.OnlineTrainingSample
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineTrainingSampleCanary

open BanditRL.OnlineTraining

theorem repeated_indices :
    (∫ i, (if i = (2 : Fin 3) then (-1 : ℝ) else 1)
      ∂(PMF.uniformOfFintype (Fin 3)).toMeasure) = 1 / 3 := by
  rw [uniform_mean]
  norm_num [Fin.sum_univ_succ, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

theorem singleton_mean (f : ℝ → Fin 1 → ℝ) (x : ℝ) :
    empirical f x = f x 0 := by
  simp [empirical]

theorem no_current_draw (f : ℝ → Fin 3 → ℝ) (a : ℕ → ℝ)
    (p : SupportPolicy (E := ℝ)) (ω ω' : Fin 2 → Fin 3) (h : ω 0 = ω' 0) :
    output fullSpace (fun _ => (1 : ℝ)) (tapeLoss f a ω) 0 p 1 =
    output fullSpace (fun _ => (1 : ℝ)) (tapeLoss f a ω') 0 p 1 := by
  apply tape_prefix f a 1 p 1 (by decide)
  intro j hj
  have eq : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj))
  exact eq.symm ▸ h

theorem exhausted_tape (f : ℝ → Fin 2 → ℝ) (ω : Fin 2 → Fin 2) (x : ℝ) :
    tapeLoss f (fun _ => 1) ω 2 x = (f x 0 : EReal) := by
  simp [tapeLoss]

end Tests.OnlineTrainingSampleCanary
