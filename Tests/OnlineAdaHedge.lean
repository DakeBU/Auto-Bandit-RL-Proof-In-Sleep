import BanditRLProof.OnlineAdaHedge
open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit BanditRL.OnlineAdaptiveEnergy
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.AdaHedgeCanary

theorem cancel_scores :
    let g := fun k : ℕ => fun j : Fin 2 =>
      if k = 0 then (if j = 0 then (1:ℝ) else 0) else (if j = 0 then -1 else 0)
    adaScore g 2 = 0 ∧ 0 < adaScale 1 g 2 := by
  intro g
  constructor
  · funext j
    by_cases h : j = 0 <;> norm_num [adaScore,g,h]
  · have hi := ada_invariant 1 g (by norm_num) 2
    apply lt_of_le_of_ne hi.1
    intro e
    have he := hi.2.1.mp e.symm 0 (by norm_num) 0 1
    norm_num [g] at he

theorem moving_ties {d : ℕ} [NeZero d] (α : ℝ) (ha : 0 < α) (b : ℕ → ℝ) (i : ℕ) :
    adaScale α (fun (k : ℕ) (_ : Fin d) => b k) i = 0 := by
  exact (ada_invariant α _ ha i).2.1.mpr (by simp)

theorem single_scale (α : ℝ) (ha : 0 < α) (g : ℕ → Fin 1 → ℝ) (i : ℕ) :
    adaScale α g i = 0 := by
  exact (ada_invariant α g ha i).2.1.mpr fun k _ j l => congrArg (g k) (Subsingleton.elim j l)

theorem initial_play {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (j : Fin d) :
    adaPlay α g 0 j = 1/(d:ℝ) := by
  simp [adaPlay,adaScale,mixPoint]

end Tests.AdaHedgeCanary
