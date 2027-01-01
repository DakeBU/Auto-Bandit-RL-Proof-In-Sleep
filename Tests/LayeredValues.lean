import BanditRLProof.RL.LayeredValues
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
namespace Tests.ChainCanary

/-- A zero terminal mean yields a zero starting value under every policy. -/
theorem zero_start {m H : ℕ} (hm : 0 < m) (hh : 0 < H) :
    ∃ M : Model (Layer m) Bool, layerSpec H 0 M ∧
      ∀ π p, runV (reverseData M H) π H p (Sum.inl ()) = 0 := by
  have ht : (0:ℝ) ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H) := ⟨le_rfl,by positivity⟩
  obtain ⟨M,hs⟩ := layer_exists m H _ hm hh ht
  refine ⟨M,hs,fun π p => ?_⟩
  rw [(layer_span m H _ M hm hh ht hs).2 π p,zero_mul]

/-- At the opposite endpoint the starting value is one under every policy. -/
theorem one_start {m H : ℕ} (hm : 0 < m) (hh : 0 < H) :
    ∃ M : Model (Layer m) Bool, layerSpec H ((Real.sqrt m)⁻¹ ^ H) M ∧
      ∀ π p, runV (reverseData M H) π H p (Sum.inl ()) = 1 := by
  have ht : (Real.sqrt m)⁻¹ ^ H ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H) :=
    ⟨by positivity,le_rfl⟩
  obtain ⟨M,hs⟩ := layer_exists m H _ hm hh ht
  refine ⟨M,hs,fun π p => ?_⟩
  rw [(layer_span m H _ M hm hh ht hs).2 π p,inv_pow,inv_mul_cancel₀ (by positivity)]

end Tests.ChainCanary
