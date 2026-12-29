import BanditRLProof.RL.ChainNeighbors

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Exhibit the deterministic Markov kernel and separate the mass of the first action in a probability integral.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainPayoff (H : ℕ) (q : Fin 4 → ℝ) (x : (Fin (H+2) × Fin 4)) : ℝ :=
  if x.1.val = H+1 then q x.2 else 0

theorem chain_kernel_realized (H : ℕ) :
    ∃ P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2)), IsMarkovKernel P ∧ ∀ x, P x = Measure.dirac (chainMove H x) := by
  refine ⟨Kernel.deterministic (chainMove H) (measurable_of_countable _), inferInstance, ?_⟩
  intro x
  exact Kernel.deterministic_apply _ _

theorem chain_payoff_range (H : ℕ) (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (x : (Fin (H+2) × Fin 4)) :
    chainPayoff H q x ∈ Set.Icc (0:ℝ) 1 := by
  unfold chainPayoff
  split
  · exact hq _
  · simp

theorem chain_expected_split (μ : Measure (Fin 4)) [IsProbabilityMeasure μ] (u v : ℝ) :
    (∫ a, if a = (0:Fin 4) then u else v ∂μ) = μ.real {0} * u + (1-μ.real {0}) * v := by
  have hmass := integral_fintype (μ := μ) (f := fun _ : Fin 4 => (1:ℝ)) Integrable.of_finite
  rw [integral_const, probReal_univ, Fin.sum_univ_succ] at hmass
  simp only [smul_eq_mul,mul_one] at hmass
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_succ]
  simp only [if_true,Fin.succ_ne_zero,if_false,smul_eq_mul,← Finset.sum_mul]
  rw [show (1:ℝ) - μ.real {0} = ∑ i : Fin 3, μ.real {i.succ} by linarith]

end BanditRLProof.PolicyGradient
