import BanditRLProof.RL.EmpiricalDeviation

/-!
Agarwal et al., June 27, 2026. A sampling calculation for Lemma A.19(2), pp. 197–198.
Bound the probability that two transition samples have a common state.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.DiscountedRL

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- A uniform state paired independently with a uniform binary action. -/
def uniformPairs (n : ℕ) [NeZero n] : Measure (Fin n × Bool) :=
  (PMF.uniformOfFintype (Fin n)).toMeasure.prod fairBit

theorem state_collision :
  ∀ (n m : ℕ) [NeZero n],
    let P := Measure.pi (fun _ : Fin m => uniformPairs n)
    P {D | ¬ Function.Injective (fun i => (D i).1)} ≤ (m:ℝ≥0∞)^2 / n := by
  intro n m hn
  letI : IsProbabilityMeasure (uniformPairs n) := by unfold uniformPairs; infer_instance
  let μ := fun _ : Fin m => uniformPairs n
  let P := Measure.pi μ
  let X := fun (i : Fin m) (ω : Fin m → Fin n × Bool) => (ω i).1
  have ind : iIndepFun X P := iIndepFun_pi (μ := μ) (X := fun _ => Prod.fst)
    (fun _ => measurable_fst.aemeasurable)
  have mass (i : Fin m) (s : Fin n) : P (X i ⁻¹' {s}) = (n:ℝ≥0∞)⁻¹ := by
    have h : MeasurePreserving (X i) P (PMF.uniformOfFintype (Fin n)).toMeasure :=
      (measurePreserving_fst (ν := fairBit)).comp (measurePreserving_eval μ i)
    rw [← Measure.map_apply h.measurable (measurableSet_singleton s), h.map_eq,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), PMF.uniformOfFintype_apply,
      Fintype.card_fin]
  let B := fun i j : Fin m => {ω | i ≠ j ∧ X i ω = X j ω}
  have pair (i j : Fin m) : P (B i j) ≤ (n:ℝ≥0∞)⁻¹ := by
    by_cases hij : i = j
    · simp [B,hij]
    let F := fun s : Fin n => X i ⁻¹' {s} ∩ X j ⁻¹' {s}
    have hsub : B i j ⊆ ⋃ s, F s := by
      intro ω h
      exact mem_iUnion.mpr ⟨X i ω,rfl,h.2.symm⟩
    have hp (s : Fin n) : P (F s) = (n:ℝ≥0∞)⁻¹ * (n:ℝ≥0∞)⁻¹ := by
      unfold F
      rw [(ind.indepFun hij).measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton s) (measurableSet_singleton s), mass, mass]
    refine (measure_mono hsub).trans ((measure_iUnion_le F).trans ?_)
    rw [tsum_fintype]
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne n)
      (ENNReal.natCast_ne_top n), one_mul]
  have hsub : {ω | ¬ Function.Injective (fun i => X i ω)} ⊆ ⋃ i, ⋃ j, B i j := by
    intro ω h
    by_contra hn'
    apply h
    intro i j he
    by_contra hij
    exact hn' (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hij,he⟩⟩)
  refine (measure_mono (μ := P) hsub).trans ((measure_iUnion_le _).trans ?_)
  calc
    _ ≤ ∑' _ : Fin m, ∑' _ : Fin m, (n:ℝ≥0∞)⁻¹ :=
      ENNReal.tsum_le_tsum fun i => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (pair i))
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul, sq, div_eq_mul_inv, mul_assoc]

end BanditRLProof.RL.UniformLoss
