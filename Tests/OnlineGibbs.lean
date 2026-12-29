import BanditRLProof.OnlineGibbs
open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.GibbsCanary

theorem unit_odds (j : Fin 1) (θ : Fin 1 → ℝ) :
    softmaxProbability θ j = 1 := by
  fin_cases j
  simpa using softmaxProbability_sum θ

theorem directional_total {d : ℕ} [NeZero d] (θ : Fin d → ℝ) :
    fderiv ℝ (fun z : Fin d → ℝ => Real.log (softmaxDenominator z)) θ (fun _ => 1) = 1 := by
  rw [(log_derivative θ).2]
  simpa using softmaxProbability_sum θ

theorem uniform_vertex :
    finiteKL (massSimplexVertex (n := 2) 1 0)
      (softmaxProbability (fun _ : Fin 2 => 0)) = Real.log 2 := by
  rw [← log_gap _ _ (vertex_mass _)]
  norm_num [entropy,massSimplexVertex,Fin.sum_univ_two,softmaxDenominator]

theorem one_loss :
    let x := fun _ : Fin 2 => (1:ℝ)/2
    let g := fun i : Fin 2 => if i = 0 then Real.log 2 else 0
    let θ := fun i => Real.log (x i) + 1 - 1 * g i
    softmaxProbability θ 0 = 1/3 ∧ softmaxProbability θ 1 = 2/3 := by
  intro x g θ
  have h : ∀ i, 0 < x i := by intro i; norm_num [x]
  have p := (entropy_update x g 1 h (by norm_num [x,Fin.sum_univ_two]) zero_lt_one).2
  unfold θ
  rw [p 0,p 1]
  norm_num [x,g,Fin.sum_univ_two,Real.exp_neg,Real.exp_log]

end Tests.GibbsCanary
