import BanditRLProof.RL.FixedRegression
open Matrix BanditRLProof.FixedRegression
namespace Tests.RegressionCanary

theorem scaling :
    let x : Fin 3 → Fin 1 → ℝ := fun _ _ => 1
    let y : Fin 3 → ℝ := ![3,4,2]
    let θ : Fin 1 → ℝ := ![2]
    let r := fun i => y i - θ ⬝ᵥ x i
    moment x = 1 ∧ estimate x y 0 = 3 ∧
    loss x θ y = 1 ∧ (∑ i, r i • x i) 0 = 3 ∧
    ((2:ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)) 0 0 = 3/2 := by
  intro x y θ r
  have hm : moment x = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [moment, x, Fin.sum_univ_succ, vecMulVec]
  refine ⟨hm, ?_⟩
  simp only [loss, estimate, hm, inv_one, one_mulVec]
  norm_num [cross, x, y, r, θ, Fin.sum_univ_succ, dotProduct, vecMulVec, vecHead, vecTail]

theorem noiseless {d n : ℕ} (x : Fin n → Fin d → ℝ) (hx : IsUnit (moment x))
    (θ : Fin d → ℝ) :
    loss x θ (fun i => θ ⬝ᵥ x i) = 0 := by
  simpa [cross] using response_loss x hx θ (fun _ => 0)

end Tests.RegressionCanary
