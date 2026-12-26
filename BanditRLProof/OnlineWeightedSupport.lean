import BanditRLProof.OnlineCurvedDomain
import BanditRLProof.OnlineTrainingTransfer
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12, pp. 24 and 37–38.
Use a positive factor for the entire sample loss. Scale curvature, preserve global support on the domain and bound the norm of every scaled support.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem curvature_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → ℝ)
    (μ : ℝ) (hc : curvature (fun x => (f x : EReal)) V.carrier μ)
    (a : ℝ) (ha : 0 < a) :
    curvature (fun x => ((a*f x : ℝ) : EReal)) V.carrier (a*μ) := by
  refine ⟨hc.1,?_⟩
  intro x hx y hy b h0 h1
  have h := hc.2 x hx y hy b h0 h1
  simp only [← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

theorem feasible_rescale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → ℝ)
    (hs : SubdifferentiableOn fullSpace (fun x => (f x : EReal)))
    (a : ℝ) (ha : 0 < a) :
    SubdifferentiableOn V (fun x => ((a*f x : ℝ) : EReal)) := by
  have h := (positive_rescale f a ha hs).1
  exact ⟨h.1,fun x _ => h.2 x (Set.mem_univ _)⟩

theorem scaled_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → ℝ)
    (hs : SubdifferentiableOn fullSpace (fun x => (f x : EReal)))
    (a : ℝ) (ha : 0 < a) (x : E) (hx : x ∈ V.carrier)
    (G : ℝ) (hb : ∀ z ∈ V.carrier, ∀ b ∈ SourceSubdifferential (fun v => (f v : EReal)) z, ‖b‖ ≤ G)
    (g : E) (hg : g ∈ SourceSubdifferential (fun v => ((a*f v : ℝ) : EReal)) x) :
    ‖g‖ ≤ a*G := by
  rw [(positive_rescale f a ha hs).2 x] at hg
  obtain ⟨b,hb',rfl⟩ := hg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (hb x hx b hb') ha.le

end BanditRL.OnlineTraining
