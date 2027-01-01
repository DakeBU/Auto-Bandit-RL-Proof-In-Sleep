import BanditRLProof.OnlineTrainingTransfer
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, printed p. 26, PDF p. 38.
At each point one bounded support is enough to bound them all. Use the concavity of log for the logistic support.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

def logisticLoss {N : ℕ} (z : Fin N → E) (y : Fin N → ℝ) (x : E) (i : Fin N) : ℝ :=
  Real.log (1 + Real.exp (-(y i * inner ℝ (z i) x)))

theorem all_supports_bounded {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V → ℝ) (R : ℝ)
    (h : ∀ x, ∃ b ∈ SourceSubdifferential (fun v => (f v : EReal)) x, ‖b‖ ≤ R) :
    ∀ x g, g ∈ SourceSubdifferential (fun v => (f v : EReal)) x → ‖g‖ ≤ R := by
  intro x g hg
  obtain ⟨b, hb, hbR⟩ := h (x + g)
  have hlow := hg (x + g)
  have hupp := hb x
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hlow
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, show x - (x + g) = -g by abel,
    inner_neg_right] at hupp
  by_contra! hgt
  have hgpos := lt_of_le_of_lt ((norm_nonneg _).trans hbR) hgt
  have lt := (real_inner_le_norm b g).trans_lt
    (mul_lt_mul_of_pos_right (lt_of_le_of_lt hbR hgt) hgpos)
  nlinarith

theorem logistic_support {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : ℕ} (z : Fin N → V) (y : Fin N → ℝ) (x : V) (i : Fin N) :
    let a := Real.exp (-(y i * inner ℝ (z i) x))
    let w := -(a / (1 + a)) • (y i • z i)
    w ∈ SourceSubdifferential (fun v => (logisticLoss z y v i : EReal)) x ∧
    ‖w‖ ≤ ‖y i • z i‖ := by
  intro a w
  have ha : 0 < a := Real.exp_pos _
  have hd : 0 < 1 + a := by positivity
  have hp : 0 < a / (1 + a) := by positivity
  refine ⟨?_, ?_⟩
  · intro u
    let m := -(y i * inner ℝ (z i) x)
    let n := -(y i * inner ℝ (z i) u)
    have hlog : a / (1 + a) * (n - m) ≤ Real.log (1 + Real.exp n) - Real.log (1 + a) := by
      have hcomb : 1 / (1 + a) + a / (1 + a) = 1 := by field_simp
      have hJ : 1 / (1 + a) * Real.log 1 + a / (1 + a) * Real.log (Real.exp (n - m))
          ≤ Real.log (1 / (1 + a) * 1 + a / (1 + a) * Real.exp (n - m)) := by
        simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2
          (show (0 : ℝ) < 1 from zero_lt_one) (Real.exp_pos (n - m)) (by positivity : 0 ≤ 1 / (1 + a)) hp.le hcomb
      have id : 1 / (1 + a) * 1 + a / (1 + a) * Real.exp (n - m) =
          (1 + Real.exp n) / (1 + a) := by
        rw [Real.exp_sub, show Real.exp m = a from rfl]
        field_simp
      rwa [Real.log_one, mul_zero, zero_add, Real.log_exp, id,
        Real.log_div (by positivity) hd.ne'] at hJ
    have hw : inner ℝ w (u - x) = a / (1 + a) * (n - m) := by
      dsimp only [w, n, m]
      rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]
      ring
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hw]
    exact add_le_of_le_sub_left hlog
  · dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hp]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_iff₀ hd).2 (by linarith))

end BanditRL.OnlineTraining
