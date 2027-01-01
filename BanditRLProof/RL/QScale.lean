import BanditRLProof.RL.QStability

/-!
Agarwal et al., June 27, 2026. Lemma A.20, pp. 198–199. Even a singleton feature family cannot achieve the displayed
Q rate with a multiplier uniform over all positive budgets and failure probabilities.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem shrinking_radius (K : ℝ) (hK : 0 < K) :
    ∃ W p : ℝ, 0 < W ∧ 0 < p ∧ p < 1 ∧
      K * Real.sqrt (Real.log (1+W) + Real.log (1/p)) < 1/2 := by
  let W : ℝ := 1/(16*K^2)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨W,1/(1+W),hw,by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  rw [one_div,one_div,inv_inv,mul_comm,← lt_div_iff₀ hK,Real.sqrt_lt' (by positivity)]
  have h1 : Real.log (1+W) ≤ W := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+W by positivity)]
  have h2 : (1/2/K)^2 = 4*W := by
    unfold W
    field_simp
    ring
  rw [h2]
  linarith

theorem scale_q :
  ∀ K : ℝ, 0 < K →
    ∃ W p : ℝ, 0 < W ∧ 0 < p ∧ p < 1 ∧
      let ν : Measure (Bool × Unit × Bool) :=
        (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (false,(),false) + Measure.dirac (true,(),false))
      let φ := fun (_ : Bool) (_ : Unit) => (0 : EuclideanSpace ℝ (Fin 1))
      let r := fun (s : Bool) (_ : Unit) => if s then (1:ℝ) else 0
      let C := weights φ W 1
      let b := K * Real.sqrt (Real.log (1 + W) + Real.log (1/p))
      IsProbabilityMeasure ν ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧ (∀ s a, r s a ∈ Icc 0 1) ∧
      b < 1/2 ∧ Measure.pi (fun _ : Fin 1 => ν)
        {D | ∀ u ∈ C, ∀ v ∈ C, deviation ν (qLoss φ r u v) D ≤ b} = 0 := by
  intro K hK
  obtain ⟨W,p,hw,hp,hp',hb⟩ := shrinking_radius K hK
  refine ⟨W,p,hw,hp,hp',?_⟩
  intro ν φ r C b
  obtain ⟨hprob,hφ,hr,_,hmean,_,_⟩ := q_failure
  refine ⟨hprob,hφ,hr,hb,?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by
    exact ⟨by simpa using hw.le,by simp⟩
  rw [show {D : Fin 1 → Bool × Unit × Bool | ∀ u ∈ C, ∀ v ∈ C,
      deviation ν (qLoss φ r u v) D ≤ b} = ∅ from ?_,measure_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro D hD
  have hd : deviation ν (qLoss φ r 0 0) D = 1/2 := by
    have hm : (∫ z, qLoss φ r 0 0 z ∂ν) = -(1/2) := hmean
    unfold deviation
    rw [hm,Fin.sum_univ_one]
    cases h : (D 0).1 <;> norm_num [qLoss,r,h]
  exact hb.not_ge (hd.symm.trans_le (hD _ h0 _ h0))

end BanditRLProof.RL.UniformLoss
