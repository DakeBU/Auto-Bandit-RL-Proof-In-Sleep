import BanditRLProof.RL.HistorySampling
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Construct the probability law on the random tape.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def seedCube (r : ℕ) : Measure (Fin r → I) :=
  Measure.pi (fun _ => volume)

theorem seed_cube_probability (r : ℕ) : IsProbabilityMeasure (seedCube r) := by
  unfold seedCube
  infer_instance

theorem seed_cube_slice {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → I) → ℝ)
    (hF : Integrable F (seedCube (n+1))) :
    (∫ ω, F ω ∂seedCube (n+1)) =
      ∫ y, (∫ z, F (i.insertNth (α := fun _ => I) z y) ∂volume) ∂seedCube n := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ => I)
    (fun _ => (volume : Measure I)) i).symm
  have hi := h.integrable_comp_of_integrable hF
  unfold seedCube
  rw [← h.integral_comp' F]
  exact integral_prod_symm _ hi

theorem seed_cube_replace {n : ℕ} (i : Fin (n+1))
    (F G : (Fin (n+1) → I) → ℝ) (hF : Integrable F (seedCube (n+1)))
    (hG : Integrable G (seedCube (n+1)))
    (he : ∀ ω, (∫ z, F (Function.update ω i z) ∂volume) =
      ∫ z, G (Function.update ω i z) ∂volume) :
    (∫ ω, F ω ∂seedCube (n+1)) = ∫ ω, G ω ∂seedCube (n+1) := by
  rw [seed_cube_slice i F hF,seed_cube_slice i G hG]
  apply integral_congr_ae
  filter_upwards with y
  have h (z : I) :
      Function.update (i.insertNth (α := fun _ => I) 0 y) i z =
        i.insertNth (α := fun _ => I) z y := by
    funext j
    revert j
    rw [i.forall_iff_succAbove]
    exact ⟨by simp,fun _ => by simp⟩
  simpa only [h] using he (i.insertNth (α := fun _ => I) 0 y)

end BanditRLProof.RL.AngularLower
