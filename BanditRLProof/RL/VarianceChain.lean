import BanditRLProof.RL.ReturnVariance
import BanditRLProof.RL.EmpiricalDeviation

/-!
Agarwal et al., June 27, 2026, p. 29. A counterexample to unrestricted randomized use of Equation (2.1).
-/

open Matrix MeasureTheory ProbabilityTheory Preorder
noncomputable section
namespace BanditRLProof.DiscountedRL

section
def shortChain : Kernel (Fin 3 × Bool) (Fin 3) :=
  Kernel.deterministic (fun x => if x.1 = 0 then 1 else 2) (measurable_of_countable _)

instance chain_markov : IsMarkovKernel shortChain := by unfold shortChain; infer_instance

def coinChoice : Kernel (Fin 3) Bool :=
  ⟨fun s => if s = 1 then fairBit else Measure.dirac false, measurable_of_countable _⟩

instance choice_markov : IsMarkovKernel coinChoice := by
  constructor
  intro s
  change IsProbabilityMeasure (if s = 1 then fairBit else Measure.dirac false)
  split <;> infer_instance

def middlePay (x : Fin 3 × Bool) : ℝ := if x = (1,true) then 1 else 0
end

section
private theorem coin_average (f : Bool → ℝ) :
    (∫ a, f a ∂fairBit) = 1/2 * f true + 1/2 * f false := by
  rw [integral_fintype (table_integrable _ _),Fintype.sum_bool]
  simp only [fair_mass,smul_eq_mul]

/-- One fair action at state one separates the two sides of the printed equation. -/
theorem chain_results :
  (∀ x, middlePay x ∈ Set.Icc 0 1) ∧
  actionValue shortChain coinChoice middlePay (1/2) (0,false) = 1/4 ∧
  varianceRhs shortChain coinChoice middlePay (1/2) (0,false) = 0 ∧
  returnVariance shortChain coinChoice middlePay (1/2) (0,false) = 1/16 ∧
  returnVariance shortChain coinChoice middlePay (1/2) (0,false) ≠
    varianceRhs shortChain coinChoice middlePay (1/2) (0,false) := by
  have hr (x) : middlePay x ∈ Set.Icc 0 1 := by unfold middlePay; split <;> simp
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  let q := actionValue shortChain coinChoice middlePay (1/2)
  let v := stateValue shortChain coinChoice middlePay (1/2)
  let u := returnVariance shortChain coinChoice middlePay (1/2)
  let b := varianceRhs shortChain coinChoice middlePay (1/2)
  let d := selectionVariance shortChain coinChoice middlePay (1/2)
  let t (x : Fin 3 × Bool) : Fin 3 := if x.1 = 0 then 1 else 2
  have hp (x) : shortChain x = Measure.dirac (t x) := by
    rw [shortChain,Kernel.deterministic_apply]
  have hc : coinChoice 1 = fairBit := by
    change (if (1:Fin 3) = 1 then fairBit else Measure.dirac false) = _
    simp
  have he : coinChoice 2 = Measure.dirac false := by
    change (if (2:Fin 3) = 1 then fairBit else Measure.dirac false) = _
    rw [if_neg (by decide)]
  obtain ⟨hv,hq⟩ := stationary_consistency shortChain coinChoice hr hγ hlt
  have eq (x) : q x = middlePay x + 1/2 * v (t x) := by
    unfold q
    rw [hq x,hp,integral_dirac]
  have v2 : v 2 = q (2,false) := by
    unfold v
    rw [hv,he,integral_dirac]
  have z : q (2,false) = 0 := by
    have a := eq (2,false)
    rw [show t (2,false) = 2 by rfl,show middlePay (2,false) = 0 by rfl,zero_add] at a
    linarith only [v2,a]
  have a1 : q (1,true) = 1 := by simpa [middlePay,t,v2,z] using eq (1,true)
  have a0 : q (1,false) = 0 := by simpa [middlePay,t,v2,z] using eq (1,false)
  have v1 : v 1 = 1/2 := by
    change v 1 = _
    have a : v 1 = ∫ i, q (1,i) ∂coinChoice 1 := hv 1
    rw [a,hc,coin_average,a1,a0]
    ring
  have ds (s) : d s = ∫ a, (q (s,a)-v s)^2 ∂coinChoice s := rfl
  have d2 : d 2 = 0 := by rw [ds,he,integral_dirac,v2];norm_num
  have d1 : d 1 = 1/4 := by rw [ds,hc,coin_average,v1,a1,a0];norm_num
  have eb (x) : b x = (1/2)^2 * ∫ a, u (t x,a) ∂coinChoice (t x) := by
    unfold b varianceRhs rowVariance
    rw [transition_average,hp,integral_dirac,integral_dirac,integral_dirac,sub_self,mul_zero,zero_add]
  have eu (x) : u x = b x + (1/2)^2 * d (t x) := by
    unfold u
    rw [total_spread shortChain coinChoice hr hγ hlt,hp,integral_dirac]
  have last (a : Bool) : u (1,a) = 0 := by
    have hx (x : Fin 3 × Bool) (ht : t x = 2) : u x = (1/2)^2 * u (2,false) := by
      rw [eu,eb,ht,he,integral_dirac,d2,mul_zero,add_zero]
    linarith only [hx (1,a) (by rfl),hx (2,false) (by rfl)]
  have miss : b (0,false) = 0 := by
    rw [eb,show t (0,false) = 1 by rfl,hc,coin_average,last,last]
    ring
  have actual : u (0,false) = 1/16 := by
    rw [eu,miss,show t (0,false) = 1 by rfl,d1]
    norm_num
  refine ⟨hr,?_,miss,actual,?_⟩
  · change q (0,false) = _
    rw [eq,show t (0,false) = 1 by rfl,v1]
    norm_num [middlePay]
  · change u (0,false) ≠ b (0,false)
    rw [actual,miss]
    norm_num
end

end BanditRLProof.DiscountedRL
