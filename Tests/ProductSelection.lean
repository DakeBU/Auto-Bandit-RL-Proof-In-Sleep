import BanditRLProof.RL.ProductSelection

namespace Tests.ProductSelectionCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem first_exchange_query (ν : Fin 1 → Measure (Fin 1)) [∀ i, IsProbabilityMeasure (ν i)]
    (ω : Fin 1 → Fin 1) (z : Fin 1) :
    (Measure.pi ν).real {Function.update ω (0 : Fin 1) z} * (ν (0 : Fin 1)).real {ω (0 : Fin 1)} =
      (Measure.pi ν).real {ω} * (ν (0 : Fin 1)).real {z} := by
  exact cell_exchange_mass ν 0 ω z

theorem later_exchange_query (ν : Fin 3 → Measure (Fin 2)) [∀ i, IsProbabilityMeasure (ν i)]
    (ω : Fin 3 → Fin 2) (z : Fin 2) :
    (Measure.pi ν).real {Function.update ω (2 : Fin 3) z} * (ν (2 : Fin 3)).real {ω (2 : Fin 3)} =
      (Measure.pi ν).real {ω} * (ν (2 : Fin 3)).real {z} := by
  exact cell_exchange_mass ν 2 ω z

theorem first_refresh_query (ν : Fin 1 → Measure (Fin 1)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Fin 1 → Fin 1) → ℝ) :
    (∫ ω, f ω ∂Measure.pi ν) = ∫ ω, ∫ z, f (Function.update ω (0 : Fin 1) z) ∂ν (0 : Fin 1) ∂Measure.pi ν := by
  exact refresh_integral ν 0 f

theorem later_refresh_query (ν : Fin 3 → Measure (Fin 2)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Fin 3 → Fin 2) → ℝ) :
    (∫ ω, f ω ∂Measure.pi ν) = ∫ ω, ∫ z, f (Function.update ω (2 : Fin 3) z) ∂ν (2 : Fin 3) ∂Measure.pi ν := by
  exact refresh_integral ν 2 f

theorem first_choice_query (J : (Fin 1 → Fin 1) → Fin 1) (hj : ∀ ω z, J (Function.update ω (J ω) z) = J ω)
    (ω : Fin 1 → Fin 1) (z : Fin 1) :
    J (Function.update ω (0 : Fin 1) z) = (0 : Fin 1) ↔ J ω = (0 : Fin 1) := by
  exact branch_preserved J hj ω 0 z

theorem later_choice_query (J : (Fin 3 → Fin 2) → Fin 3) (hj : ∀ ω z, J (Function.update ω (J ω) z) = J ω)
    (ω : Fin 3 → Fin 2) (z : Fin 2) :
    J (Function.update ω (2 : Fin 3) z) = (2 : Fin 3) ↔ J ω = (2 : Fin 3) := by
  exact branch_preserved J hj ω 2 z

theorem first_selected_query (ν : Fin 1 → Measure (Fin 1)) [∀ i, IsProbabilityMeasure (ν i)]
    (J : (Fin 1 → Fin 1) → Fin 1) (hj : ∀ ω z, J (Function.update ω (J ω) z) = J ω)
    (f : (Fin 1 → Fin 1) → Fin 1 → ℝ) (hf : ∀ ω z, f (Function.update ω (J ω) z) = f ω) :
    (∫ ω, f ω (ω (J ω)) ∂Measure.pi ν) = ∫ ω, ∫ z, f ω z ∂ν (J ω) ∂Measure.pi ν := by
  exact selected_integral ν J hj f hf

theorem later_selected_query (ν : Fin 3 → Measure (Fin 2)) [∀ i, IsProbabilityMeasure (ν i)]
    (J : (Fin 3 → Fin 2) → Fin 3) (hj : ∀ ω z, J (Function.update ω (J ω) z) = J ω)
    (f : (Fin 3 → Fin 2) → Fin 2 → ℝ) (hf : ∀ ω z, f (Function.update ω (J ω) z) = f ω) :
    (∫ ω, f ω (ω (J ω)) ∂Measure.pi ν) = ∫ ω, ∫ z, f ω z ∂ν (J ω) ∂Measure.pi ν := by
  exact selected_integral ν J hj f hf

end Tests.ProductSelectionCanary
