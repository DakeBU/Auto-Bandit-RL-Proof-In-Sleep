import BanditRLProof.OnlineMixCharge
open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.MixChargeCanary

theorem flat_needed :
    let θ := fun i : Fin 2 => if i = 0 then (1:ℝ) else 0
    mixCharge 0 θ θ = -1/2 := by
  intro θ
  have h1 : mixValue 0 θ = 1 := by
    simp only [mixValue,if_true]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      simp only [θ]
      split <;> norm_num
    · exact Finset.le_sup' θ (mem_univ 0)
  have h0 : mixValue 0 (θ-θ) = 0 := by simp [mixValue]
  rw [mix_difference _ _ _ le_rfl,h1,h0]
  norm_num [mixPoint,θ,Fin.sum_univ_two]

theorem first_signal :
    let g := fun i : Fin 2 => if i = 0 then (1:ℝ) else 0
    0 < mixCharge 0 0 g := by
  intro g
  have h := charge_bounds 0 (0 : Fin 2 → ℝ) g le_rfl (by simp)
  apply lt_of_le_of_ne h.1
  intro e
  have he := (h.2.2.2 rfl).mp e.symm 0 1
  norm_num [g] at he

theorem equal_feedback {d : ℕ} [NeZero d] (b : ℝ) :
    mixCharge 0 (0 : Fin d → ℝ) (fun _ => b) = 0 :=
  (zero_charge _ _ (by simp)).mpr (by simp)

theorem one_action (θ g : Fin 1 → ℝ) : mixCharge 0 θ g = 0 :=
  (zero_charge θ g (fun i j => congrArg θ (Subsingleton.elim i j))).mpr
    (fun i j => congrArg g (Subsingleton.elim i j))

end Tests.MixChargeCanary
