import BanditRLProof.RL.AngleEmbedding

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Represent the angular mean by the inner product of two vectors.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def pairWeight (d : ℕ) (θ : Fin (d/2) → ℝ) : Fin d → ℝ :=
  (2*((d/2:ℕ):ℝ))⁻¹ • pairVector d θ

theorem pair_inner (d : ℕ) (a θ : Fin (d/2) → ℝ) :
    pairVector d θ ⬝ᵥ pairVector d a = ∑ j, Real.cos (a j - θ j) := by
  unfold dotProduct
  rw [← (pairSlots d).sum_comp (fun i => pairVector d θ i * pairVector d a i),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [pair_first,pair_second,pair_unused,mul_zero,sum_const_zero,add_zero,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub,mul_comm (Real.cos _),mul_comm (Real.sin _)]

theorem pair_length (d : ℕ) (a : Fin (d/2) → ℝ) :
    pairVector d a ⬝ᵥ pairVector d a = ((d/2:ℕ):ℝ) := by
  simp [pair_inner]

theorem pair_weight_continuous (d : ℕ) : Continuous (pairWeight d) := by
  exact continuous_const.smul (pair_vector_continuous d)

theorem pair_linear (d : ℕ) (θ a : Fin (d/2) → ℝ) :
    pairWeight d θ ⬝ᵥ pairVector d a = circleMean a θ := by
  rw [pairWeight,smul_dotProduct,smul_eq_mul,pair_inner,circleMean,div_eq_inv_mul]

end BanditRLProof.RL.AngularLower
