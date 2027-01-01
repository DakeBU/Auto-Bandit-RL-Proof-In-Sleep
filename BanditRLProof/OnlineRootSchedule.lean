import BanditRLProof.OnlineGuessingLogarithm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 4.10, pp. 13–14, 19–20 and 37–38.
A concrete proportionality constant of one in the reciprocal square-root schedule. Derive the corresponding Lipschitz guarantee from the shared variable-step projection bound.
-/

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def rootSchedule (L : ℝ) (t : ℕ) : ℝ :=
  1 / (L * Real.sqrt (t+1))

def rootEstimate (D L : ℝ) (T : ℕ) : ℝ :=
  D^2 / (2 * rootSchedule L (T-1)) +
    ∑ t ∈ range T, rootSchedule L t / 2 * L^2

def logEstimate (μ L : ℝ) (T : ℕ) : ℝ :=
  L^2 / (2*μ) * (1+Real.log T)

theorem root_positive (L : ℝ) (hL : 0 < L) (t : ℕ) :
    0 < rootSchedule L t := by
  unfold rootSchedule
  positivity

theorem root_antitone (L : ℝ) (hL : 0 < L) :
    Antitone (rootSchedule L) := by
  intro i j hij
  unfold rootSchedule
  have hp : 0 < L * Real.sqrt (i+1) := by positivity
  exact one_div_le_one_div_of_le hp (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hij)) hL.le)

theorem root_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (D L : ℝ) (hL : 0 < L)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (ht : 0 < T) (hx : x₁ ∈ V.carrier)
    (hd : ∀ x ∈ V.carrier, ∀ y ∈ V.carrier, ‖x-y‖ ≤ D)
    (hl : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t))
    (hg : LegalFeedback V (rootSchedule L) loss x₁ p T)
    (hb : ∀ t < T, ‖selected V (rootSchedule L) loss x₁ p t‖ ≤ L)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (rootSchedule L) loss x₁ p u T ≤ rootEstimate D L T := by
  have h := regret_variable_bound V (rootSchedule L) loss x₁ p hx T ht
    (fun i _ => root_positive L hL i) (fun i _ => root_antitone L hL (Nat.le_succ i))
    hl hg D hd u hu
  apply h.trans
  apply le_trans (sub_le_self _ (div_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (root_positive L hL (T-1)).le)))
  unfold rootEstimate
  refine add_le_add le_rfl (sum_le_sum fun t h => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t (mem_range.mp h)) 2)
    (half_pos (root_positive L hL t)).le

end BanditRL.OnlineSubgradientPolicy
