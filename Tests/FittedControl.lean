import BanditRLProof.RL.FittedControl
import BanditRLProof.RL.EmpiricalDeviation
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.FixedRegression (Batch)
noncomputable section
open BanditRLProof.DiscountedRL.FittedControl
namespace Tests.FittedControlCanary

open scoped Classical

def row : Kernel (Bool × Unit) Bool := Kernel.const _ fairBit

def signal (x : Bool × Unit) : ℝ := if x.1 then 1 else 0

theorem null_pair :
    inherent row signal (1/2) (Measure.dirac (false,())) {0} = 0 ∧
      backup row signal (1/2) 0 (true,()) = 1 := by
  haveI : IsMarkovKernel row := by unfold row; infer_instance
  have hv (x : Bool × Unit) : backup row signal (1/2) 0 x = signal x := by
    simp [backup,maxValue]
  refine ⟨?_,by rw [hv]; rfl⟩
  have hr : ∀ x, signal x ∈ Set.Icc (0:ℝ) 1 := by
    intro x
    unfold signal
    split <;> norm_num
  apply (closure_iff row signal (1/2) (Measure.dirac (false,())) {0} (by norm_num)
    (by norm_num) hr (Finset.singleton_nonempty _) (by simp; norm_num)).mpr
  intro g hg
  obtain rfl := Finset.mem_singleton.mp hg
  refine ⟨0,Finset.mem_singleton_self _,?_⟩
  rw [Filter.EventuallyEq,ae_dirac_iff (Set.to_countable _).measurableSet]
  rw [hv]
  rfl

def oneRow (s : Bool) : Batch Bool Unit 1 :=
  ⟨fun _ => (false,()),fun _ => 0,fun _ => s⟩

def pick (s : Bool) : Bool × Unit → ℝ := if s then signal else 0

theorem legal_pick (s : Bool) : pick s ∈ ({0,signal} : Finset (Bool × Unit → ℝ)) ∧
    ∀ f ∈ ({0,signal} : Finset (Bool × Unit → ℝ)),
      empirical (1/2) (oneRow s) 0 (pick s) ≤ empirical (1/2) (oneRow s) 0 f := by
  constructor
  · cases s <;> simp [pick]
  · intro f _
    cases s <;> simp [empirical,oneRow,pick,signal,label,maxValue,sq_nonneg]

theorem reuse_gap :
    (∫ s, label (1/2) (pick s) 0 s ∂fairBit) = 1/4 ∧
    (∫ s, backup row 0 (1/2) (pick s) (false,()) ∂fairBit) = 1/8 := by
  have hm (s : Bool) : backup row 0 (1/2) (pick s) (false,()) =
      if s then 1/4 else 0 := by
    rw [backup,row,Kernel.const_apply,integral_fintype Integrable.of_finite,Fintype.sum_bool,
      fair_mass,fair_mass]
    cases s <;> norm_num [pick,signal,maxValue]
  simp_rw [hm]
  constructor <;> rw [integral_fintype Integrable.of_finite,Fintype.sum_bool,fair_mass,fair_mass]
    <;> norm_num [pick,signal,label,maxValue]

theorem zero_rows (D : Batch Bool Unit 0) (γ : ℝ) (f g : Bool × Unit → ℝ) :
    empirical γ D g f = 0 := by simp [empirical]

end Tests.FittedControlCanary
