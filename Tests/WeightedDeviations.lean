import BanditRLProof.RL.WeightedDeviations
import Tests.GenerativeSampling
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary
noncomputable section
namespace Tests.SpreadCanary

def rule : Kernel Bool Unit := Kernel.deterministic (fun _ => ()) measurable_const
instance : IsMarkovKernel rule := by unfold rule; infer_instance

private theorem valid (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp

theorem exact_weight {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) :
    let v := rowVariance model (stateValue model rule reward γ)
    (∀ x, v x = 1/4) ∧
    (1 - γ • policyMatrix model rule)⁻¹ *ᵥ (fun x => Real.sqrt (v x)) =
      fun _ => (1-γ)⁻¹ / 2 := by
  intro v
  let V := stateValue model rule reward γ
  have hv (s : Bool) : V s = reward (s,()) + γ * ∫ t, V t ∂fairBit := by
    have h : V s = actionValue model rule reward γ (s,()) :=
      deterministic_consistency model (fun _ => ()) valid hγ hlt s
    rw [h,(stationary_consistency model rule valid hγ hlt).2 (s,())]
    rfl
  have hd : V true = V false + 1 := by
    have a := hv false
    have b := hv true
    simp only [reward,Bool.false_eq_true,ite_false,ite_true] at a b
    linarith
  have hx (x) : v x = 1/4 := by
    change (∫ s, (V s)^2 ∂model x) - (∫ s, V s ∂model x)^2 = _
    rw [model,Kernel.const_apply,integral_fintype (table_integrable _ _),
      integral_fintype (table_integrable _ _)]
    simp only [Fintype.sum_bool,fair_mass,smul_eq_mul,hd]
    ring
  refine ⟨hx,?_⟩
  symm
  apply (fixedPoint_iff_resolvent (policyMatrix_stochastic model rule) hγ hlt _ _).mp
  funext x
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,policyMatrix_action]
  have hs : Real.sqrt (v x) = 1/2 := by
    rw [hx,Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num
  simp only [hs,integral_const,probReal_univ,one_smul]
  have hp := sub_pos.mpr hlt
  field_simp
  ring

theorem zero_discount (x : Bool × Unit) :
    returnVariance model rule reward 0 x = 0 ∧
    1/4 ≤ tailSpread model rule reward 0 x ∧
    ((1 - (0:ℝ) • policyMatrix model rule)⁻¹ *ᵥ
      (fun y => Real.sqrt (rowVariance model (stateValue model rule reward 0) y))) x = 1/2 := by
  have h := spread_results model rule reward 0 valid le_rfl zero_lt_one
  obtain ⟨hv,hw⟩ := exact_weight (γ := 0) le_rfl zero_lt_one
  have a := h.2.1 x
  have b := h.2.2.1 x
  rw [hv] at b
  rw [hw]
  exact ⟨by simpa using a,by simpa using b,by norm_num⟩

end Tests.SpreadCanary
