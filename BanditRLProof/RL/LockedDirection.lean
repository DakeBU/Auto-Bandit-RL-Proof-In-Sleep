import BanditRLProof.RL.LockedVisitation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–127.
Every linear map sends the zero gradient to zero, ruling out a direction represented by advantage plus a state offset on all rows.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def preconditionedTableStep {S A : Type*} [Fintype S] [Fintype A]
    (J : (S → A → ℝ) → ℝ)
    (L : EuclideanSpace ℝ (S × A) →ₗ[ℝ] EuclideanSpace ℝ (S × A))
    (η : ℝ) (θ : S → A → ℝ) (s : S) (a : A) : ℝ :=
  (tableVector θ + η • L (gradient (tableObjective J) (tableVector θ))) (s,a)

theorem locked_zero_gradient (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) (v : EuclideanSpace ℝ (Bool × Bool)) :
    gradient (tableObjective (logitReturn P (Measure.dirac false) (1/2) lockedPay)) v = 0 := by
  have e : tableObjective (logitReturn P (Measure.dirac false) (1/2) lockedPay) =
      fun _ => 0 := funext fun _ => (locked_return P hP _ false).trans rfl
  rw [e]
  simp [gradient]

theorem locked_no_update (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1)
    (L : EuclideanSpace ℝ (Bool × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Bool × Bool))
    (η : ℝ) (θ : Bool → Bool → ℝ) :
    preconditionedTableStep (logitReturn P (Measure.dirac false) (1/2) lockedPay) L η θ = θ := by
  funext s a
  rw [preconditionedTableStep,locked_zero_gradient _ hP,map_zero,smul_zero,add_zero]
  rfl

theorem locked_no_offset (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1)
    (L : EuclideanSpace ℝ (Bool × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Bool × Bool)) :
    let η := Real.log 2
    let z := preconditionedTableStep (logitReturn P (Measure.dirac false) (1/2) lockedPay) L (Real.log 2) 0
    ¬ ∃ v : Bool → ℝ, ∀ s a, z s a = η / (1-1/2) * lockedAdv P s a + η * v s := by
  intro η z
  rintro ⟨v,hv⟩
  have h := hv true true
  have e := hv true false
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  norm_num [z,η,locked_no_update P hP,locked_advantage P hP] at h e
  linarith

end BanditRLProof.PolicyGradient
