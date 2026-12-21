import BanditRLProof.OnlineSmoothCriterion
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineSmoothCriterionCanary

theorem real_model : upperModel (fun x : ℝ => |x|) 2
    (fun x => ContinuousLinearMap.toSpanSingleton ℝ (2*x)) := by
  intro x h
  change |x+h|^2 ≤ |x|^2 + h*(2*x) + 2/2 * |h|^2
  simp only [sq_abs]
  exact le_of_eq (by ring)

theorem real_smooth : smoothRelative (fun x : ℝ => |x|) (fun x => |x|^2) univ 2 := by
  have hp : normLaw (fun x : ℝ => |x|) :=
    ⟨abs_nonneg,fun _ => abs_eq_zero,fun a b => abs_mul a b,abs_add_le⟩
  exact (model_smooth hp (by norm_num) real_model).2

theorem gradient_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {s : ℝ} {G : E → E →L[ℝ] ℝ}
    (hp : normLaw p) (hs : 0 ≤ s) (hm : upperModel p s G) {H : E → E →L[ℝ] ℝ}
    (hn : upperModel p s H) : G = H := by
  funext x
  exact ((model_smooth hp hs hm).1 x).unique ((model_smooth hp hs hn).1 x)

end Tests.OnlineSmoothCriterionCanary
