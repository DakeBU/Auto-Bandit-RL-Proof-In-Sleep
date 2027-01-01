import BanditRLProof.OnlineSubgradientPolicy
import BanditRLProof.OnlineHuber
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Draw uniformly by index, including repetitions. The current observation is unavailable to the prediction.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

def empirical {N : ℕ} (f : E → Fin N → ℝ) (x : E) : ℝ :=
  (∑ i, f x i) / (N : ℝ)

def tapeLoss {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ) (α : ℕ → ℝ)
    (ω : Fin T → Fin N) (t : ℕ) (x : E) : EReal :=
  ((α t * f x (if h : t < T then ω ⟨t,h⟩ else 0) : ℝ) : EReal)

theorem uniform_mean {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    (∫ i, g i ∂(PMF.uniformOfFintype (Fin N)).toMeasure) = (∑ i, g i) / (N : ℝ) := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

theorem tape_prefix {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ) (α : ℕ → ℝ)
    (η : ℝ) (p : SupportPolicy (E := E)) (t : ℕ) (ht : t ≤ T)
    (ω ω' : Fin T → Fin N) (heq : ∀ j : Fin T, j.val < t → ω j = ω' j) :
    output fullSpace (fun _ => η) (tapeLoss f α ω) 0 p t =
      output fullSpace (fun _ => η) (tapeLoss f α ω') 0 p t := by
  apply output_prefix _ _ _ _ _ _ _ _ (fun _ _ => rfl)
  intro s hs
  have h := hs.trans_le ht
  funext x
  simp only [tapeLoss, dif_pos h, heq ⟨s,h⟩ hs]

end BanditRL.OnlineTraining
