import BanditRLProof.RL.CircleSign

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Control the second moment of each score increment by the loss of alignment.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem jump_square (u v s : ℝ) :
    BanditRLProof.FixedRegression.signMass u true * (s + scoreJump u v true)^2 +
      BanditRLProof.FixedRegression.signMass u false * (s + scoreJump u v false)^2 = binaryEnergy u s v := by
  simp [BanditRLProof.FixedRegression.signMass, scoreJump, binaryEnergy,neg_div, sub_eq_add_neg]

theorem circle_jump_budget {m : ℕ} (hm : 0 < m) (a θ s : Fin m → ℝ) :
    let u := circleMean a θ
    let v := fun j => Real.sin (a j - θ j)/(2*m)
    3*m*(BanditRLProof.FixedRegression.signMass u true * (∑ j, (s j + scoreJump u (v j) true)^2) +
      BanditRLProof.FixedRegression.signMass u false * (∑ j, (s j + scoreJump u (v j) false)^2) - ∑ j, (s j)^2) ≤
      4*(1/2-u) := by
  intro u v
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have src (j : Fin m) : 3*(m:ℝ)^2*(binaryEnergy u (s j) (v j) - (s j)^2)
      ≤ 2*(1-Real.cos (a j - θ j)) :=
    binary_energy_cost m u (s j) _ _ hm' (circle_mean_abs hm a θ)
      (Real.cos_sq_add_sin_sq _)
  have total := sum_le_sum (s := univ) fun j _ => src j
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [mul_sum,mul_sum,← sum_add_distrib]
  simp_rw [jump_square]
  have he : 2*((m:ℝ)*1 - ∑ j, Real.cos (a j - θ j)) = 4*m*(1/2-u) := by
    dsimp [u,circleMean]
    field_simp
    ring
  rw [he] at total
  apply le_of_mul_le_mul_left _ hm'
  linarith only [total]

end BanditRLProof.RL.AngularLower
