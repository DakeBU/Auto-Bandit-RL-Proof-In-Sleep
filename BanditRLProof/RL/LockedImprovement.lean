import BanditRLProof.RL.LockedDirection

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–127.
Compare the unchanged policy with the displayed tilt. The second point mass gives a strict failure of the proposed improvement lower bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def rowPartition {A : Type*} [Fintype A] (z D : A → ℝ) (c : ℝ) : ℝ :=
  ∑ a, softmaxProbability z a * Real.exp (c * D a)

theorem locked_partition (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) :
    rowPartition (0 : Bool → ℝ) (lockedAdv P true) (Real.log 2 / (1-1/2)) = 5/4 := by
  have h : Real.log 2 / (1-1/2) * (1/2) = Real.log 2 := by ring
  have e : Real.log 2 / (1-1/2) * (-(1/2)) = -Real.log 2 := by ring
  rw [rowPartition,Fintype.sum_bool,locked_advantage P hP,locked_advantage P hP]
  simp only [if_true,Bool.false_eq_true,if_false,h,e,Real.exp_neg,
    Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  norm_num [softmaxProbability,softmaxDenominator]

theorem locked_policy_obstruction (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1)
    (L : EuclideanSpace ℝ (Bool × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Bool × Bool)) :
    let c : ℝ := Real.log 2 / (1-1/2)
    let z := preconditionedTableStep (logitReturn P (Measure.dirac false) (1/2) lockedPay) L (Real.log 2) 0
    let Z := rowPartition (0 : Bool → ℝ) (lockedAdv P true) c
    softmaxProbability (z true) true = 1/2 ∧
      softmaxProbability (0 : Bool → ℝ) true * Real.exp (c * lockedAdv P true true) / Z = 4/5 := by
  intro c z Z
  have hp : Real.log 2 / (1-1/2) * (1/2) = Real.log 2 := by ring
  unfold Z z c
  rw [locked_no_update P hP,locked_partition P hP,locked_advantage P hP]
  simp only [if_true,hp,Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  norm_num [softmaxProbability,softmaxDenominator]

theorem locked_improvement_obstruction (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1)
    (L : EuclideanSpace ℝ (Bool × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Bool × Bool)) :
    let η := Real.log 2
    let μ := Measure.dirac true
    let Z := fun s => rowPartition (0 : Bool → ℝ) (lockedAdv P s) (η / (1-1/2))
    let z := preconditionedTableStep (logitReturn P (Measure.dirac false) (1/2) lockedPay) L (Real.log 2) 0
    logitReturn P μ (1/2) lockedPay z - logitReturn P μ (1/2) lockedPay 0 <
      (1-1/2) / η * (∑ s, μ.real {s} * Real.log (Z s)) := by
  intro η μ Z z
  have hη : 0 < η := Real.log_pos (by norm_num)
  have hm : μ.real {true} = 1 := by
    rw [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton true),ENNReal.toReal_one]
  have hn : μ.real {false} = 0 := by simp [μ,measureReal_def]
  have hz : Z true = 5/4 := locked_partition P hP
  have hp : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  unfold z
  rw [locked_no_update P hP,sub_self,Fintype.sum_bool,hm,hn,hz,zero_mul,add_zero,one_mul]
  exact mul_pos (div_pos (by norm_num) hη) hp

end BanditRLProof.PolicyGradient
