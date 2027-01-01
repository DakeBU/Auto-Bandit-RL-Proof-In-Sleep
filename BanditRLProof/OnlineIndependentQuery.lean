import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Equation (3.1) follows by integrating the independent query and sample against a product law.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory

noncomputable section

namespace BanditRL.OnlineToBatch

theorem independent_query {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure D} [IsProbabilityMeasure ρ]
    (f : E → D → ℝ) (hf : Measurable (Function.uncurry f))
    (X : Ω → E) (Z : Ω → D) (hx : Measurable X) (hz : Measurable Z)
    (hlaw : P.map Z = ρ) (hind : IndepFun X Z P)
    (hi : Integrable (fun ω => f (X ω) (Z ω)) P) :
    Integrable (fun ω => ∫ z, f (X ω) z ∂ρ) P ∧
    (∫ ω, ∫ z, f (X ω) z ∂ρ ∂P) = ∫ ω, f (X ω) (Z ω) ∂P := by
  let g := Function.uncurry f
  have hXZ := hx.prodMk hz
  have hmap : P.map (fun ω => (X ω, Z ω)) = (P.map X).prod ρ := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hz.aemeasurable).mp hind
  have hg : Integrable g ((P.map X).prod ρ) := by
    rw [← hmap]
    exact (integrable_map_measure hf.aestronglyMeasurable hXZ.aemeasurable).mpr hi
  have hF := hg.integral_prod_left
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hx.aemeasurable).mp hF, ?_⟩
  calc
    _ = ∫ x, ∫ z, g (x, z) ∂ρ ∂(P.map X) :=
      (integral_map hx.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map X).prod ρ) := (integral_prod g hg).symm
    _ = ∫ ω, f (X ω) (Z ω) ∂P := by
      rw [← hmap]
      exact integral_map hXZ.aemeasurable hf.aestronglyMeasurable

theorem equation_3_1 {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure D} [IsProbabilityMeasure ρ]
    (f : E → D → ℝ) (hf : Measurable (Function.uncurry f))
    (Z : ℕ → Ω → D) (X : ℕ → Ω → E) (α : ℕ → ℝ) (T : ℕ)
    (hz : ∀ t < T, Measurable (Z t)) (hlaw : ∀ t < T, P.map (Z t) = ρ)
    (hx : ∀ t < T, Measurable (X t)) (hind : ∀ t < T, IndepFun (X t) (Z t) P)
    (hi : ∀ t < T, Integrable (fun ω => f (X t ω) (Z t ω)) P) :
    Integrable (fun ω => ∑ t ∈ range T, α t * ∫ z, f (X t ω) z ∂ρ) P ∧
    Integrable (fun ω => ∑ t ∈ range T, α t * f (X t ω) (Z t ω)) P ∧
    (∫ ω, ∑ t ∈ range T, α t * ∫ z, f (X t ω) z ∂ρ ∂P) =
      ∫ ω, ∑ t ∈ range T, α t * f (X t ω) (Z t ω) ∂P := by
  have hq := fun t (ht : t < T) =>
    independent_query f hf (X t) (Z t) (hx t ht) (hz t ht) (hlaw t ht) (hind t ht) (hi t ht)
  have hF : ∀ t ∈ range T,
      Integrable (fun ω => α t * ∫ z, f (X t ω) z ∂ρ) P :=
    fun t ht => (hq t (mem_range.mp ht)).1.const_mul (α t)
  have hL : ∀ t ∈ range T,
      Integrable (fun ω => α t * f (X t ω) (Z t ω)) P :=
    fun t ht => (hi t (mem_range.mp ht)).const_mul (α t)
  refine ⟨integrable_finset_sum _ hF, integrable_finset_sum _ hL, ?_⟩
  rw [integral_finset_sum _ hF, integral_finset_sum _ hL]
  refine sum_congr rfl fun t ht => ?_
  rw [integral_const_mul, integral_const_mul, (hq t (mem_range.mp ht)).2]

end BanditRL.OnlineToBatch
