import BanditRLProof.RL.FiniteApproximation

open MeasureTheory
open scoped ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.FiniteApproximationCanary

theorem zero_envelope (H : ℕ) :
    uniformRate H (fun _ (_ : Bool) (_ : ℕ) => (0:ℝ)) (finiteRadius 0 2) := by
  simpa using bounded_class H (fun _ (_ : Bool) (_ : ℕ) => (0:ℝ)) 0 le_rfl
    (fun _ _ _ => ⟨measurable_const,fun _ => by simp⟩)

theorem singleton_radius (B p : ℝ) (m : ℕ) :
    finiteRadius B (Fintype.card Unit) m p = B * Real.sqrt (2 * Real.log (2/p) / m) := by
  simp [finiteRadius]

end Tests.FiniteApproximationCanary
