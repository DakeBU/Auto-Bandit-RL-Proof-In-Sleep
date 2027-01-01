import BanditRLProof.LowerBounds.CommonDensityOverlap
import Mathlib.Probability.Distributions.Gaussian.Real
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 202–205. Single-observation comparison for the proposed repair.
The same test function must be used under the two laws.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.LowerBounds

/-- Affinity of a pair of density functions supplied relative to the same measure. -/
def affinity {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ) :=
  ∫ x, Real.sqrt (p x * q x) ∂μ

theorem density_contrast :
  ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ),
    Integrable p μ → Integrable q μ → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
    (∫ x, p x ∂μ) = 1 → (∫ x, q x ∂μ) = 1 →
    (∫ x, |p x - q x| ∂μ)^2 ≤ 4 * (1 - affinity μ p q ^ 2) := by
  intro X _ μ p q hp hq hp0 hq0 hp1 hq1
  let u := fun x => Real.sqrt (p x)
  let v := fun x => Real.sqrt (q x)
  let r := fun x => Real.sqrt (p x * q x)
  let a := fun x => (u x - v x)^2
  let b := fun x => (u x + v x)^2
  have hr : Integrable r μ := by
    have he : r = fun x => u x * v x := by
      funext x
      exact Real.sqrt_mul (hp0 x) _
    rw [he]
    exact (memLp_sqrt_of_integrable_nonneg hp hp0).integrable_mul
      (memLp_sqrt_of_integrable_nonneg hq hq0)
  have ha : a = fun x => (p x + q x) - 2 * r x := by
    funext x
    simp only [a,r,u,v,Real.sqrt_mul (hp0 x)]
    nlinarith only [Real.sq_sqrt (hp0 x),Real.sq_sqrt (hq0 x)]
  have hb : b = fun x => (p x + q x) + 2 * r x := by
    funext x
    simp only [b,r,u,v,Real.sqrt_mul (hp0 x)]
    nlinarith only [Real.sq_sqrt (hp0 x),Real.sq_sqrt (hq0 x)]
  have hi : Integrable (fun x => p x + q x) μ := hp.add hq
  have ia : Integrable a μ := by rw [ha]; exact (hp.add hq).sub (hr.const_mul 2)
  have ib : Integrable b μ := by rw [hb]; exact (hp.add hq).add (hr.const_mul 2)
  have hx : (fun x => Real.sqrt (a x * b x)) = fun x => |p x - q x| := by
    funext x
    dsimp only [a,b,u,v]
    rw [← mul_pow,Real.sqrt_sq_eq_abs,show ∀ a b : ℝ, (a-b)*(a+b) = a^2-b^2 by intros;ring,
      Real.sq_sqrt (hp0 x),Real.sq_sqrt (hq0 x)]
  have h := integral_sqrt_mul_sq_le ia ib (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  rw [hx,ha,hb,integral_sub hi (hr.const_mul 2),
    integral_add hi (hr.const_mul 2)] at h
  simp only [integral_add hp hq,hp1,hq1,integral_const_mul] at h
  refine h.trans (le_of_eq ?_)
  change _ = 4 * (1 - (∫ x, r x ∂μ)^2)
  ring

theorem midpoint_product (r t x : ℝ) :
    Real.sqrt (gaussianPDFReal r 1 x * gaussianPDFReal t 1 x) =
      Real.exp (-((r-t)^2)/8) * gaussianPDFReal ((r+t)/2) 1 x := by
  have hp := gaussianPDFReal_nonneg r 1 x
  have hq := gaussianPDFReal_nonneg t 1 x
  have hm := gaussianPDFReal_nonneg ((r+t)/2) 1 x
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hm)).mp ?_
  rw [Real.sq_sqrt (mul_nonneg hp hq)]
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, mul_pow,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  rw [mul_left_comm (Real.exp _) _ (Real.exp _),← Real.exp_add,← pow_two]
  congr 2
  ring

theorem unit_affinity :
  ∀ (r t : ℝ), affinity volume (gaussianPDFReal r 1) (gaussianPDFReal t 1) =
    Real.exp (-((r-t)^2)/8) := by
  intro r t
  unfold affinity
  simp_rw [midpoint_product]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one]

theorem bounded_contrast :
  ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q f : X → ℝ),
    Integrable p μ → Integrable q μ → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
    (∫ x, p x ∂μ) = 1 → (∫ x, q x ∂μ) = 1 →
    Measurable f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    ((∫ x, p x * f x ∂μ) - ∫ x, q x * f x ∂μ)^2 ≤ 1 - affinity μ p q ^ 2 := by
  intro X _ μ p q f hp hq hp0 hq0 hp1 hq1 hf hb
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2
  have ip := hp.mul_bdd hf.aestronglyMeasurable hfb
  have iq := hq.mul_bdd hf.aestronglyMeasurable hfb
  have idif : Integrable (fun x => p x - q x) μ := hp.sub hq
  have idf : Integrable (fun x => p x * f x - q x * f x) μ := ip.sub iq
  let z := fun x => 2 * (p x * f x - q x * f x) - (p x - q x)
  have hz : ∀ x, |z x| ≤ |p x - q x| := by
    intro x
    have hi : |2 * f x - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [(hb x).1,(hb x).2])
    have he : z x = (p x - q x) * (2 * f x - 1) := by dsimp [z];ring
    rw [he,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  have iz : Integrable z μ := (idf.const_mul 2).sub idif
  have h : |∫ x, z x ∂μ| ≤ ∫ x, |p x - q x| ∂μ :=
    (abs_integral_le_integral_abs).trans (integral_mono iz.abs idif.abs hz)
  dsimp only [z] at h
  rw [integral_sub (idf.const_mul _) idif,integral_const_mul,integral_sub ip iq,
    integral_sub hp hq,hp1,hq1,sub_self,sub_zero] at h
  have hs := (sq_le_sq₀ (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)).mpr h
  rw [sq_abs,mul_pow] at hs
  linarith only [hs,density_contrast μ p q hp hq hp0 hq0 hp1 hq1]

theorem unit_test :
  ∀ (r t : ℝ) (f : ℝ → ℝ), Measurable f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    |(∫ x, f x ∂gaussianReal r 1) - ∫ x, f x ∂gaussianReal t 1| ≤ |r-t| / 2 := by
  intro r t f hf hb
  have h := bounded_contrast volume (gaussianPDFReal r 1) (gaussianPDFReal t 1) f
    (integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _)
    (gaussianPDFReal_nonneg _ _) (gaussianPDFReal_nonneg _ _)
    (integral_gaussianPDFReal_eq_one _ one_ne_zero) (integral_gaussianPDFReal_eq_one _ one_ne_zero) hf hb
  rw [unit_affinity r t, pow_two (Real.exp _),← Real.exp_add] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ |r-t| / 2)).mp
  rw [sq_abs,div_pow,sq_abs]
  refine h.trans ?_
  linarith only [Real.add_one_le_exp (-((r-t)^2)/8 + -((r-t)^2)/8)]

end BanditRLProof.LowerBounds
