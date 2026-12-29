import BanditRLProof.RL.VScale

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.VScaleCanary

theorem eventually_small : ∀ᶠ m : ℕ in atTop, unionVScale m < 1/1000 :=
  union_scale_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))

theorem two_state_counts :
    ∀ᶠ m : ℕ in atTop, unionVScale m < 1 ∧ unionVScale (2*m) < 1 := by
  have h : ∀ᶠ m : ℕ in atTop, unionVScale m < 1 :=
    union_scale_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨N,fun m hm => ⟨hN m hm,hN _ (by omega)⟩⟩

end Tests.VScaleCanary
