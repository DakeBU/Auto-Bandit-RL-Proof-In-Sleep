import BanditRLProof.OnlineTrainingTransfer
import BanditRLProof.OnlineHinge
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineTrainingTransferCanary

open BanditRL.OnlineTraining

theorem affine_law (i : Fin 2) :
    SubdifferentiableOn fullSpace (fun x : ℝ => ((inner ℝ (1 : ℝ) x + i.val : ℝ) : EReal)) := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _, 0, _, rfl⟩, ?_⟩
  intro x _
  rw [affine_subdifferential]
  exact Set.singleton_nonempty _

theorem tripled_slope (i : Fin 2) (x : ℝ) :
    SourceSubdifferential (fun v : ℝ => ((3 * (inner ℝ (1 : ℝ) v + i.val) : ℝ) : EReal)) x =
      {(3 : ℝ)} := by
  rw [(positive_rescale (fun v => inner ℝ (1 : ℝ) v + i.val)
    3 (by norm_num) (affine_law i)).2, affine_subdifferential]
  simp

theorem signed_step (u : ℝ) (p : SupportPolicy (E := ℝ)) :
    trainingGap (fun x (i : Fin 2) => inner ℝ (1 : ℝ) x + i.val)
        (fun _ => 1) (fun _ => 1) (-1) p 1 u ≤
      (∫ ω : Fin 1 → Fin 2, regret fullSpace (fun _ => -1)
        (tapeLoss (fun x (i : Fin 2) => inner ℝ (1 : ℝ) x + i.val) (fun _ => 1) ω)
          0 p u 1 ∂Measure.pi (fun _ : Fin 1 => (PMF.uniformOfFintype (Fin 2)).toMeasure)) := by
  have hi : Measurable (fun i : Fin 2 => (i.val : ℝ)) := Measurable.of_discrete
  have m : Measurable (fun r : ℝ × Fin 2 => inner ℝ (1 : ℝ) r.1 + (r.2.val : ℝ)) :=
    by
      simp only [show ∀ x y : ℝ, inner ℝ x y = x*y from fun x y => RCLike.inner_apply' x y, one_mul]
      exact measurable_fst.add (hi.comp measurable_snd)
  simpa using tape_conversion (T := 1) (by decide)
    (fun x (i : Fin 2) => inner ℝ (1 : ℝ) x + i.val) m affine_law
    (fun _ => 1) (fun _ _ => zero_lt_one) (-1) p u

theorem constant_objective (u : ℝ) (T : ℕ) (p : SupportPolicy (E := ℝ)) :
    trainingGap (fun _ (_ : Fin 3) => 5) (fun _ => 2) (fun _ => 2) 1 p T u = 0 := by
  simp [trainingGap, empirical]

end Tests.OnlineTrainingTransferCanary
