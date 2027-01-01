import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
Agarwal et al., June 27, 2026. Conditional identity on p. 104. Recover conditional means
from a supplied measurable history and observation with a joint kernel law.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem kernel_mean_integrable {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (K : Kernel Y B) [IsMarkovKernel K]
    (L : B → ℝ) (hm : Measurable L) (hi : Integrable (L ∘ Prod.snd) (ρ ⊗ₘ K)) :
    Integrable (fun y => ∫ b, L b ∂K y) ρ := by
  have h := ((Measure.integrable_compProd_iff hi.1).mp hi).2
  exact h.mono' (hm.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => norm_integral_le_integral_norm L)

theorem history_mean :
  ∀ {Ω Y B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Y) (D : Ω → B)
    (K : Kernel Y B) [IsMarkovKernel K] (L : B → ℝ),
    MeasurePreserving (fun ω => (past ω,D ω)) P ((P.map past) ⊗ₘ K) →
    Measurable L → Integrable (L ∘ D) P →
    P[L ∘ D | MeasurableSpace.comap past ‹MeasurableSpace Y›] =ᵐ[P]
      fun ω => ∫ b, L b ∂K (past ω) := by
  intro Ω Y B _ _ _ P _ past D K _ L hj hm hi
  have hx : Measurable past := hj.measurable.fst
  haveI : IsProbabilityMeasure (P.map past) := Measure.isProbabilityMeasure_map hx.aemeasurable
  have hi' : Integrable (L ∘ Prod.snd) (P.map past ⊗ₘ K) :=
    (hj.integrable_comp (hm.comp measurable_snd).aestronglyMeasurable).mp hi
  have hv := kernel_mean_integrable (P.map past) K L hm hi'
  let v := fun y => ∫ b, L b ∂K y
  have hvm : Measurable v := hm.stronglyMeasurable.integral_kernel.measurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := v ∘ past) hx.comap_le hi
    (fun _ _ _ => (hv.comp_measurable hx).integrableOn) ?_ ?_).symm
  · rintro _ ⟨s,hs,rfl⟩ _
    have he := setIntegral_map (μ := P) (hs.prod (MeasurableSet.univ (α := B)))
      (hm.comp measurable_snd).aestronglyMeasurable hj.measurable.aemeasurable
    rw [hj.map_eq,Measure.setIntegral_compProd hs MeasurableSet.univ hi'.integrableOn,
      Set.mk_preimage_prod,Set.preimage_univ,Set.inter_univ] at he
    simp only [Measure.restrict_univ] at he
    exact (setIntegral_map hs hv.1 hx.aemeasurable).symm.trans he
  · exact (hvm.comp (Measurable.of_comap_le (le_refl _))).aestronglyMeasurable

end BanditRLProof.RL.BellmanRank
