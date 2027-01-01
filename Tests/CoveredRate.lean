import BanditRLProof.RL.CoveredRate

open MeasureTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.CoveredRateCanary

theorem one_group {G Z : Type*} [MeasurableSpace Z] (H : ℕ)
    (L : ℕ → G → Z → ℝ) (r : ℕ → ℝ → ℝ)
    (h : uniformRate H (fun i (g : ↥(Set.univ : Set G)) => L i g.val) r) :
    uniformRate H L r := by
  simpa using covered_rate H L (fun _ : Unit => Set.univ) r
    (fun _ => ⟨(),Set.mem_univ _⟩) (fun _ => h)

theorem two_groups (L : ℕ → ℕ → Unit → ℝ) (r : ℕ → ℝ → ℝ)
    (U : Bool → Set ℕ) (h : ∀ g, g ∈ U true ∨ g ∈ U false)
    (hu : ∀ i, uniformRate 2 (fun j (g : ↥(U i)) => L j g.val) r) :
    uniformRate 2 L (fun m p => r m (p / 2)) := by
  have hh (g) : ∃ i, g ∈ U i := by
    rcases h g with ht|hf
    · exact ⟨true,ht⟩
    · exact ⟨false,hf⟩
  simpa using covered_rate 2 L U r hh hu

end Tests.CoveredRateCanary
