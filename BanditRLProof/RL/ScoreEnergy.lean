import BanditRLProof.OFULConfidenceEllipsoid

/-!
Agarwal et al., June 27, 2026. The contraction step of Lemma A.16, p. 195. Bound the energy of a weighted
score directly for any positive definite initial matrix, without a matrix inversion formula.
-/

open Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.UniformNoise

theorem score_energy :
  ∀ {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ), V.PosDef →
    ∀ (x : ℕ → Ω → Fin d → ℝ) (u : ℕ → Ω → ℝ) (n : ℕ) (w : Ω),
    let M := V + finiteHorizonFeatureGram x n w
    let y := finiteHorizonNoiseScore x u n w
    (matrixNorm M⁻¹ y)^2 ≤ ∑ t ∈ Finset.range n, (u t w)^2 ∧
    ∀ r : ℝ, 0 ≤ r → (∀ t < n, |u t w| ≤ 2 * r) →
      matrixNorm M⁻¹ y ≤ 2 * r * Real.sqrt n := by
  intro Ω d V hV x u n w M y
  let z := M⁻¹.mulVec y
  let a := fun i => dotProduct z (x i w)
  have hp : M.PosDef := hV.add_posSemidef (finiteHorizonFeatureGram_posSemidef x n w)
  have hz : M.mulVec z = y.ofLp := posDef_mulVec_nonsingInv_mulVec M hp _
  have hy : dotProduct z y = ∑ i ∈ Finset.range n, a i * u i w :=
    inner_finiteHorizonNoiseScore_eq_sum_projection_mul_noise x u n w (WithLp.toLp 2 z)
  have hn : 0 ≤ dotProduct z (V.mulVec z) := hV.posSemidef.dotProduct_mulVec_nonneg _
  have hs : ∑ i ∈ Finset.range n, (a i)^2 ≤ dotProduct z y := by
    rw [← hz]
    unfold M
    rw [Matrix.add_mulVec,dotProduct_add]
    apply le_add_of_nonneg_of_le hn
    unfold finiteHorizonFeatureGram
    rw [dotProduct_mulVec_eq_quadraticForm,prefixFeatureGram_quadraticForm_eq_sum_sq]
    exact Finset.sum_le_sum fun i _ => by
      unfold a
      rw [dotProduct_comm]
      exact le_rfl
  have hsum : 2 * dotProduct z y ≤
      (∑ i ∈ Finset.range n, (a i)^2) + ∑ i ∈ Finset.range n, (u i w)^2 := by
    rw [hy,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (a i - u i w)]
  have he : (matrixNorm M⁻¹ y)^2 ≤ ∑ t ∈ Finset.range n, (u t w)^2 := by
    rw [matrixNorm_sq M⁻¹ hp.inv,dotProduct_comm]
    change dotProduct z y ≤ _
    linarith only [hs,hsum]
  refine ⟨he,?_⟩
  intro r hr h
  apply le_of_sq_le_sq _ (by positivity)
  apply he.trans
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (2*r)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sq_abs (u i w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i (Finset.mem_range.mp hi)) _
    _ = _ := by
      rw [mul_pow (2*r) (Real.sqrt n),Real.sq_sqrt (by positivity)]
      simp [mul_comm]

end BanditRLProof.RL.UniformNoise
