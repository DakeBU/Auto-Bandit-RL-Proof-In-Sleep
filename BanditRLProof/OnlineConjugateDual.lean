import BanditRLProof.OnlineFiniteConjugate

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Combine all conjugate pairs to prove Example 4.18 with the existing dual support and an attained signed maximum on the closed coordinate ball.
-/

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace BanditRL.OnlineConvex

theorem conjugate_bound {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (u x : EuclideanSpace ℝ ι) :
    inner ℝ u x ≤ coordLp q u * coordLp p x := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  by_cases hp : p = ∞
  · have hq := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).mp hp
    rw [hp, hq, real_inner_comm, mul_comm]
    exact coordinate_endpoint_bound x u
  by_cases hq : q = ∞
  · rw [(ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq, hq]
    exact coordinate_endpoint_bound u x
  exact finite_conjugate_bound p q hc hp hq u x

theorem conjugate_witness {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (u : EuclideanSpace ℝ ι) :
    ∃ x : EuclideanSpace ℝ ι, coordLp p x ≤ 1 ∧ inner ℝ u x = coordLp q u := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  by_cases hp : p = ∞
  · rw [hp, (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).mp hp]
    exact coordinate_top_witness u
  by_cases hq : q = ∞
  · rw [(ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq, hq]
    exact coordinate_one_witness u
  exact finite_conjugate_witness p q hc hp hq u

theorem source_example4_18 {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (u : EuclideanSpace ℝ ι) :
    dualSize (coordLp p) u = coordLp q u ∧
      IsGreatest ((fun x => inner ℝ u x) '' {x | coordLp p x ≤ 1}) (coordLp q u) := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  obtain ⟨x,hx,he⟩ := conjugate_witness p q hc u
  have greatest : IsGreatest ((fun y => inner ℝ u y) '' {y | coordLp p y ≤ 1})
      (coordLp q u) := by
    refine ⟨⟨x,hx,he⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have hn := (coordinate_norm_law q (ENNReal.HolderConjugate.one_le q p)).1 u
    exact (conjugate_bound p q hc u y).trans (mul_le_of_le_one_right hn hy)
  exact ⟨greatest.csSup_eq, greatest⟩

end BanditRL.OnlineConvex
