import BanditRLProof.RL.DiscountedSampleBound
import Tests.VarianceComparison
import Tests.ComponentBounds
import Tests.GenerativeSampling

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.VariationCanary
noncomputable section
namespace Tests.StationaryCanary

def mix : Kernel Bool Bool := Kernel.const _ (env false (false,false))
instance : IsMarkovKernel mix := by unfold mix; infer_instance
abbrev realEnv := Tests.CompareCanary.env true

private theorem valid (x) : pay x ∈ Set.Icc 0 1 := by unfold pay; split <;> simp
private theorem disc : (0:ℝ) ≤ 1/2 := by norm_num
private theorem lt : (1:ℝ)/2 < 1 := by norm_num

private theorem avg (x) (v : Bool → ℝ) :
    (∫ s, v s ∂env false x) = (v false + v true) / 2 := by
  change (∫ s, v s ∂empiricalRow (fun i => bits false x i ())) = _
  rw [row_average,Fin.sum_univ_two]
  norm_num [bits]

private theorem step (K : Kernel (Bool × Bool) Bool) [IsMarkovKernel K] (s : Bool) :
    let w := stateValue K mix pay (1/2)
    w s = ((pay (s,false) + 1/2 * ∫ y,w y ∂K (s,false)) +
      (pay (s,true) + 1/2 * ∫ y,w y ∂K (s,true))) / 2 := by
  intro w
  obtain ⟨a,b⟩ := stationary_consistency K mix valid disc lt
  refine (a s).trans ?_
  rw [show mix s = env false (false,false) by rw [mix,Kernel.const_apply],avg,b,b]

theorem tie_loss :
    stateValue (env false) mix pay (1/2) = topV (env false) pay (1/2) ∧
    actionValue realEnv mix pay (1/2) (false,false) = 1/4 ∧
    topQ realEnv pay (1/2) (false,false) = 1/2 ∧
    ∃ g : Bool → Bool,
      stateValue (env false) (Kernel.deterministic g (measurable_of_countable g)) pay (1/2) =
        topV (env false) pay (1/2) ∧ evalQ realEnv pay (1/2) g ≤ actionValue realEnv mix pay (1/2) := by
  have h : stateValue (env false) mix pay (1/2) = topV (env false) pay (1/2) := by
    have a := step (env false) false
    have b := step (env false) true
    norm_num [avg,pay] at a b
    rw [(tied false).1]
    funext s
    cases s <;> norm_num [val,pay] <;> linarith only [a,b]
  refine ⟨h,?_,?_,lower_selector realEnv (env false) mix valid disc lt h⟩
  · have a := step realEnv false
    have b := step realEnv true
    rw [(stationary_consistency realEnv mix valid disc lt).2]
    norm_num [realEnv,Tests.CompareCanary.env,Kernel.deterministic_apply,integral_dirac,
      Tests.CompareCanary.next,pay] at a b ⊢
    linarith only [a,b]
  · change topQ realEnv Tests.CompareCanary.pay (1/2) _ = _
    rw [(Tests.CompareCanary.opposite true).2.1]
    norm_num [Tests.CompareCanary.q,Tests.CompareCanary.pay,Tests.CompareCanary.v,
      Tests.CompareCanary.next]

end Tests.StationaryCanary
end

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary
noncomputable section
namespace Tests.StationaryEventCanary

abbrev Row := Bool × Bool
abbrev Block := Fin 1000000 → Bool
def blocks : Measure Block := Measure.pi (fun _ => fairBit)
instance : IsProbabilityMeasure blocks := by unfold blocks; infer_instance
def law : Measure (Row → Block) := Measure.pi (fun _ => blocks)
instance : IsProbabilityMeasure law := by unfold law; infer_instance
def draw (x : Row) (i : Fin 1000000) (ω : Row → Block) := ω x i
def env : Kernel Row Bool := Kernel.const _ fairBit
instance : IsMarkovKernel env := by unfold env; infer_instance
def gain (x : Row) : ℝ := if x.1 then 1 else 0

private theorem apply_pair (γ ε : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (he : 0 < ε)
    (budget : 4096 * 2 * 2 / (1-γ)^3 * (12 / ε^2) ≤ 4000000) :
    ∃ E : Set (Row → Block), MeasurableSet E ∧ 3/4 ≤ law.real E ∧ ∀ ω ∈ E,
      let H := sampledKernel draw ω
      (ε ≤ 1 → ‖topQ H gain γ - topQ env gain γ‖ ≤ ε) ∧
      (ε ≤ 1 / Real.sqrt (1-γ) → ∀ (π : Kernel Bool Bool) [IsMarkovKernel π],
        stateValue H π gain γ = topV H gain γ →
        ‖actionValue env π gain γ - topQ env gain γ‖ ≤ ε) := by
  have hx (x i) : Measurable (draw x i) := (measurable_pi_apply i).comp (measurable_pi_apply x)
  have row (x : Row) : MeasurePreserving (fun ω => ω x) law blocks :=
    measurePreserving_eval (fun _ : Row => blocks) x
  have hl (x i) : law.map (draw x i) = fairBit :=
    ((measurePreserving_eval (fun _ : Fin 1000000 => fairBit) i).comp (row x)).map_eq
  have hi (x) : iIndepFun (draw x) law := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hx x i).aemeasurable)).mpr
    simp only [hl]
    exact (row x).map_eq
  have hj : iIndepFun (fun x ω i => draw x i ω) law :=
    iIndepFun_pi (μ := fun _ : Row => blocks) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hr (x) : gain x ∈ Set.Icc 0 1 := by unfold gain; split <;> simp
  rw [show (3:ℝ)/4 = 1-1/4 by norm_num]
  apply random_sample_results law env draw gain γ (1/4) ε inferInstance inferInstance hx hi hj
    (by intro x i; rw [hl,env,Kernel.const_apply]) hr hγ hlt (by norm_num) (by norm_num) he
  have hh : Real.log (4096 * (Fintype.card Bool:ℝ) * Fintype.card Bool / (1/4)) ≤ 12 := by
    rw [show 4096 * (Fintype.card Bool:ℝ) * Fintype.card Bool / (1/4) = 2^16 by norm_num,
      Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  apply le_trans (b := 4096 * 2 * 2 / (1-γ)^3 * (12 / ε^2))
  · simp only [Fintype.card_bool,Nat.cast_ofNat] at hh ⊢
    have := sub_pos.mpr hlt
    gcongr
  · norm_num at budget ⊢
    exact budget

theorem both :
    ∃ E : Set (Row → Block), MeasurableSet E ∧ 3/4 ≤ law.real E ∧ ∀ ω ∈ E,
      let H := sampledKernel draw ω
      ‖topQ H gain (1/2) - topQ env gain (1/2)‖ ≤ 1 ∧
      ∀ (π : Kernel Bool Bool) [IsMarkovKernel π],
        stateValue H π gain (1/2) = topV H gain (1/2) →
        ‖actionValue env π gain (1/2) - topQ env gain (1/2)‖ ≤ 1 := by
  obtain ⟨E,m,p,h⟩ := apply_pair (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨E,m,p,fun ω hw => ⟨(h ω hw).1 le_rfl,(h ω hw).2 ?_⟩⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),one_mul,Real.sqrt_le_iff]
  norm_num

theorem larger :
    ∃ E : Set (Row → Block), MeasurableSet E ∧ 3/4 ≤ law.real E ∧ ∀ ω ∈ E,
      let H := sampledKernel draw ω
      ∀ (π : Kernel Bool Bool) [IsMarkovKernel π],
        stateValue H π gain (3/4) = topV H gain (3/4) →
        ‖actionValue env π gain (3/4) - topQ env gain (3/4)‖ ≤ 2 := by
  obtain ⟨E,m,p,h⟩ := apply_pair (3/4) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨E,m,p,fun ω hw => (h ω hw).2 ?_⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),mul_comm,
    ← le_div_iff₀ (by norm_num : (0:ℝ) < 2),Real.sqrt_le_iff]
  norm_num

end Tests.StationaryEventCanary
