import BanditRLProof.OnlineCombine
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
import BanditRLProof.OnlineLinearLower

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.3, pp. 50–51.
Average the output at a fixed history. Boundedness and measurability give an integrable section of a randomized learner.
-/

open Finset MeasureTheory BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

def meanLinearPolicy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → LinearPolicy (E := E)) :
    LinearPolicy (E := E) :=
  fun t u => ∫ ω, A ω t u ∂μ

theorem mean_linear_run {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → LinearPolicy (E := E)) (g : ℕ → E) (t : ℕ) :
    linearRun (meanLinearPolicy μ A) g t = ∫ ω, linearRun (A ω) g t ∂μ := by
  rfl

theorem policy_seed_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Domain (E := E)) (hb : Bornology.IsBounded V.carrier)
    (A : Ω → LinearPolicy (E := E)) (hm : ∀ t u, AEStronglyMeasurable (fun ω => A ω t u) μ)
    (ha : ∀ t u, ∀ᵐ ω ∂μ, A ω t u ∈ V.carrier) (t : ℕ) (u : Fin t → E) :
    Integrable (fun ω => A ω t u) μ := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine Integrable.of_bound (hm t u) C ?_
  filter_upwards [ha t u] with ω hω
  exact hC _ hω

end BanditRL.OnlineLower
