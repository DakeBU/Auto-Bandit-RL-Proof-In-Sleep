import BanditRLProof.RL.TwoMoveLogits

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111–112 and 115–116.
Proposition 9.7. A positive discount and reward give a strict midpoint gap for the value defined by the shared trajectory law. Recover the unweighted calculation as a separate positive scale.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem fork_gap (r c : ℝ) :
    (1/2) * (c * twoMoveMean r (pairedLogits (Real.log 3))) +
      (1/2) * (c * twoMoveMean r (pairedLogits (-Real.log 3))) -
      c * twoMoveMean r (pairedLogits 0) = c * r / 16 := by
  obtain ⟨hp,hm,hz⟩ := fork_endpoints r
  rw [hp,hm,hz]
  ring

theorem positive_fork_gap (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ¬ ConcaveOn ℝ Set.univ (fun θ => c * twoMoveMean r θ) := by
  intro h
  have hmid := h.2 (Set.mem_univ (pairedLogits (Real.log 3))) (Set.mem_univ (pairedLogits (-Real.log 3)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [fork_midpoint] at hmid
  simp only [smul_eq_mul] at hmid
  have hp : 0 < c * r / 16 := by positivity
  linarith only [hmid,hp,fork_gap r c]

theorem fork_discounted (r γ : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hg : 0 ≤ γ) (hl : γ < 1)
    (θ : Fin 5 → Bool → ℝ) [IsMarkovKernel (softmaxTable θ)] :
    stateValue (Kernel.deterministic forkStep (measurable_of_countable _)) (softmaxTable θ) (forkPay r) γ 0 =
      γ * twoMoveMean r θ := by
  rw [fork_value _ _ _ hr hg hl,softmax_table_mass,softmax_table_mass,two_move_mean]
  ring

theorem proposition_9_7 (r γ : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ h : ∀ θ : Fin 5 → Bool → ℝ, IsMarkovKernel (softmaxTable θ),
      ¬ ConcaveOn ℝ Set.univ (fun θ =>
        letI := h θ
        stateValue (Kernel.deterministic forkStep (measurable_of_countable _)) (softmaxTable θ) (forkPay r) γ 0) := by
  let h : ∀ θ : Fin 5 → Bool → ℝ, IsMarkovKernel (softmaxTable θ) :=
    fun θ => softmax_table_markov θ
  refine ⟨h,?_⟩
  have eq : (fun θ =>
      letI := h θ
      stateValue (Kernel.deterministic forkStep (measurable_of_countable _)) (softmaxTable θ)
        (forkPay r) γ 0) = fun θ => γ * twoMoveMean r θ := by
    funext θ
    letI := h θ
    exact fork_discounted r γ ⟨hr.1.le,hr.2⟩ hg.1.le hg.2 θ
  rw [eq]
  exact positive_fork_gap r γ hr.1 hg.1

end BanditRLProof.PolicyGradient
