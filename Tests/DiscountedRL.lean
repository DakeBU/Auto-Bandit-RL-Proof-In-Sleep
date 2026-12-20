import BanditRLProof.RL.StationaryOccupancy
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

namespace Tests.DiscountedRL

open Matrix BanditRLProof.DiscountedRL

namespace ResolventChecks

/-- Both states move to true. Column mass is not normalized. -/
def jump : Matrix Bool Bool ℝ := Matrix.of fun _ j => if j then 1 else 0

theorem jump_stochastic : jump ∈ rowStochastic ℝ Bool := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    cases j <;> simp [jump]
  · intro i
    simp [jump]

example : jump ∉ colStochastic ℝ Bool := by
  intro h
  have := sum_col_of_mem_colStochastic h false
  simp [jump] at this

/-- Reward one at true and zero at false, discount one half. -/
example : (fun i : Bool => if i then (2:ℝ) else 1) =
    (1 - (1/2:ℝ) • jump)⁻¹ *ᵥ (fun i : Bool => if i then 1 else 0) := by
  apply (fixedPoint_iff_resolvent jump_stochastic (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) _ _).mp
  funext i
  cases i <;> norm_num [mulVec, dotProduct, Fintype.sum_bool, jump]

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (h : P ∈ rowStochastic ℝ ι) (r : ι → ℝ) :
    r = (1 - (0:ℝ) • P)⁻¹ *ᵥ r := by
  apply (fixedPoint_iff_resolvent h le_rfl zero_lt_one r r).mp
  simp

example : ¬ IsUnit (1 - (1:ℝ) • (1 : Matrix Bool Bool ℝ)) := by simp

example (r : Fin 0 → ℝ) : r = (1 - (1/2:ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ))⁻¹ *ᵥ r := by
  apply (fixedPoint_iff_resolvent (Submonoid.one_mem _) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) r r).mp
  exact Subsingleton.elim _ _

end ResolventChecks

#print axioms BanditRLProof.DiscountedRL.norm_mulVec_le_of_rowStochastic
#print axioms BanditRLProof.DiscountedRL.discounted_residual_lower
#print axioms BanditRLProof.DiscountedRL.isUnit_discounted_residual
#print axioms BanditRLProof.DiscountedRL.fixedPoint_iff_resolvent

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.DiscountedRL
open scoped NNReal

noncomputable section
namespace StationaryChecks

def hold : Kernel (ℕ × Bool) ℕ := Kernel.deterministic Prod.fst measurable_fst
instance : IsMarkovKernel hold := by unfold hold; infer_instance

def refuse : Kernel ℕ Bool := Kernel.deterministic (fun _ => false) measurable_const
instance : IsMarkovKernel refuse := by unfold refuse; infer_instance

def pay (x : ℕ × Bool) : ℝ := cond x.2 1 0
theorem pay_bounds (x : ℕ × Bool) : pay x ∈ Set.Icc 0 1 := by
  rcases x with ⟨s, _ | _⟩ <;> simp [pay]

/-- Countably many states. Policy never plays true, even at the start. -/
theorem forced_start (s : ℕ) :
    refuse s {true} = 0 ∧ stateValue hold refuse pay (1/2) s = 0 ∧
    actionValue hold refuse pay (1/2) (s,true) = 1 := by
  have hc := stationary_consistency hold refuse pay_bounds (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have hs := hc.1 s
  have ha := hc.2 (s,false)
  have hb := hc.2 (s,true)
  have hf : refuse s = Measure.dirac false := Kernel.deterministic_apply _ _
  have ht (a : Bool) : hold (s,a) = Measure.dirac s := Kernel.deterministic_apply _ _
  rw [hf, integral_dirac] at hs
  rw [ht, integral_dirac] at ha hb
  simp only [pay, Bool.cond_false, Bool.cond_true] at ha hb
  refine ⟨by simp [hf], ?_, ?_⟩ <;> unfold pay at * <;> linarith

/-- Arbitrary Bernoulli policy at discount zero, so only the initial draw contributes. -/
theorem randomized_start (s : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    stateValue hold (Kernel.const ℕ (PMF.bernoulli p hp).toMeasure) pay 0 s = p.toReal := by
  let π := Kernel.const ℕ (PMF.bernoulli p hp).toMeasure
  have hc := stationary_consistency hold π pay_bounds (le_refl 0) zero_lt_one
  rw [hc.1, Kernel.const_apply]
  simp_rw [hc.2, zero_mul, add_zero]
  exact PMF.bernoulli_expectation hp

example {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) :
    IsUnit (1 - γ • policyMatrix P π) :=
  isUnit_discounted_residual (policyMatrix_stochastic P π) hγ hlt

end StationaryChecks

#print axioms BanditRLProof.DiscountedRL.stationary_consistency
#print axioms BanditRLProof.DiscountedRL.deterministic_consistency
#print axioms BanditRLProof.DiscountedRL.stationary_resolvent
#print axioms StationaryChecks.forced_start
#print axioms StationaryChecks.randomized_start

end

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open scoped Ring

noncomputable section
namespace StationaryChecks

/-- At zero discount the entire probability is at the supplied start. -/
theorem zero_discount_mass (x : ℕ × Bool) :
    (occupancy (transition hold refuse) 0 x).real {x} = 1 := by
  have h := countable_stationary_occupation hold refuse le_rfl zero_lt_one x x
  rw [h.2.2, tsum_eq_single 0]
  · simp [marginal_zero, measureReal_def]
  · intro n hn
    simp [zero_pow hn]

/-- The action forbidden by the policy still occupies the first time step. -/
theorem forced_occupation (s : ℕ) :
    (occupancy (transition hold refuse) (1/2) (s,true)).real {x | x.2 = true} = 1/2 := by
  let D : Set (ℕ × Bool) := {x | x.2 = true}
  have hr : D.indicator (1 : ℕ × Bool → ℝ) = pay := by
    funext x
    rcases x with ⟨n, _ | _⟩ <;> simp [pay, D]
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  rw [← normalized_inverse_event (transition hold refuse) hγ hlt (s,true) D,
    ← expected_resolvent _ (eventPay_bounds D) hγ hlt, hr]
  change (1 - (1:ℝ)/2) * actionValue hold refuse pay (1/2) (s,true) = 1/2
  rw [(forced_start s).2.2]
  norm_num

end StationaryChecks

#print axioms BanditRLProof.DiscountedRL.countable_stationary_resolvent
#print axioms BanditRLProof.DiscountedRL.countable_stationary_occupation
#print axioms BanditRLProof.DiscountedRL.finite_stationary_occupation
#print axioms StationaryChecks.zero_discount_mass
#print axioms StationaryChecks.forced_occupation

end

end Tests.DiscountedRL
