import BanditRLProof.RL.SoftmaxKernel

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111–112 and 115–116.
Deterministic five-state example in Figure 9.1. Bellman consistency for the discounted trajectory value gives one factor of the discount on the unique nonzero reward.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def forkStep (x : Fin 5 × Bool) : Fin 5 :=
  if x.1 = 0 then (if x.2 then 2 else 1)
  else if x.1 = 1 then (if x.2 then 3 else 4) else x.1

def forkPay (r : ℝ) (x : Fin 5 × Bool) : ℝ :=
  if x = (1,true) then r else 0

theorem fork_rewards (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (x : Fin 5 × Bool) :
    forkPay r x ∈ Set.Icc (0:ℝ) 1 := by
  unfold forkPay
  split
  · exact hr
  · simp

theorem fork_absorbs (π : Kernel (Fin 5) Bool) [IsMarkovKernel π]
    (r γ : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hg : 0 ≤ γ) (hl : γ < 1)
    (s : Fin 5) (hs : 2 ≤ s) :
    stateValue (Kernel.deterministic forkStep (measurable_of_countable _)) π (forkPay r) γ s = 0 := by
  let P := Kernel.deterministic forkStep (measurable_of_countable _)
  obtain ⟨hv,hq⟩ := stationary_consistency P π (fork_rewards r hr) hg hl
  have h0 : s ≠ 0 := by omega
  have h1 : s ≠ 1 := by omega
  have ha (a : Bool) : actionValue P π (forkPay r) γ (s,a) =
      γ * stateValue P π (forkPay r) γ s := by
    rw [hq]
    simp [P,Kernel.deterministic_apply,forkStep,forkPay,h0,h1]
  have e := hv s
  simp only [ha,integral_const,probReal_univ,one_smul] at e
  exact (mul_eq_zero.mp (show (1-γ) * stateValue P π (forkPay r) γ s = 0 by
    linarith only [e])).resolve_left (sub_pos.mpr hl).ne'

theorem fork_value (π : Kernel (Fin 5) Bool) [IsMarkovKernel π]
    (r γ : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hg : 0 ≤ γ) (hl : γ < 1) :
    stateValue (Kernel.deterministic forkStep (measurable_of_countable _)) π (forkPay r) γ 0 =
      γ * (π 0).real {false} * (π 1).real {true} * r := by
  let P := Kernel.deterministic forkStep (measurable_of_countable _)
  obtain ⟨hv,hq⟩ := stationary_consistency P π (fork_rewards r hr) hg hl
  have row (s : Fin 5) : stateValue P π (forkPay r) γ s =
      (π s).real {true} * (forkPay r (s,true) + γ * stateValue P π (forkPay r) γ (forkStep (s,true))) +
      (π s).real {false} * (forkPay r (s,false) + γ * stateValue P π (forkPay r) γ (forkStep (s,false))) := by
    rw [hv,integral_fintype Integrable.of_finite,Fintype.sum_bool,hq,hq]
    simp only [P,Kernel.deterministic_apply,integral_dirac,smul_eq_mul]
  have e (i : Fin 5) (hi : 2 ≤ i) : stateValue P π (forkPay r) γ i = 0 :=
    fork_absorbs π r γ hr hg hl i hi
  have h1 : stateValue P π (forkPay r) γ 1 = (π 1).real {true} * r := by
    rw [row]
    norm_num [forkStep,forkPay,e 3 (by decide),e 4 (by decide)]
  change stateValue P π (forkPay r) γ 0 = _
  rw [row]
  norm_num [forkStep,forkPay,e 2 (by decide),h1]
  ring

end BanditRLProof.PolicyGradient
