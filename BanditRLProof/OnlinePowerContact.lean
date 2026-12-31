import BanditRLProof.OnlineGroupPower
import BanditRLProof.OnlineConjugateDual
import BanditRLProof.OnlineNormCurvature
import BanditRLProof.OnlineStrongGap
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 82–84.
Use conjugate balls to identify a point of equality and a dual quadratic upper bound.
-/

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineBregman
open scoped ENNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem coord_square_pairing {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (x z : EuclideanSpace ℝ ι) :
    2 * inner ℝ z x ≤ coordLp p x ^ 2 + coordLp q z ^ 2 := by
  nlinarith only [conjugate_bound p q hc z x, sq_nonneg (coordLp p x - coordLp q z)]

theorem coord_square_contact {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (x : EuclideanSpace ℝ ι) :
    ∃ z : EuclideanSpace ℝ ι, 2 * inner ℝ z x = coordLp p x ^ 2 + coordLp q z ^ 2 := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  have hp := coordinate_norm_law (ι := ι) p (ENNReal.HolderConjugate.one_le p q)
  have hq := coordinate_norm_law (ι := ι) q (ENNReal.HolderConjugate.one_le q p)
  obtain ⟨v,hv,he⟩ := conjugate_witness q p (by rw [add_comm,hc]) x
  let z := coordLp p x • v
  refine ⟨z,le_antisymm (coord_square_pairing p q hc x z) ?_⟩
  have hl : coordLp q z ≤ coordLp p x := by
    rw [show z = coordLp p x • v from rfl,hq.2.2.1,abs_of_nonneg (hp.1 x)]
    exact mul_le_of_le_one_right (hp.1 x) hv
  have hu := pow_le_pow_left₀ (hq.1 z) hl 2
  have hz : inner ℝ z x = coordLp p x * coordLp p x := by
    rw [show z = coordLp p x • v from rfl,real_inner_smul_left,real_inner_comm,he]
  nlinarith only [hu,hz]

theorem coord_contact_upper {ι : Type*} [Fintype ι] (p : ℝ≥0∞) {q : ℝ}
    (hq : 2 ≤ q) (hc : p⁻¹ + (ENNReal.ofReal q)⁻¹ = 1)
    (x z : EuclideanSpace ℝ ι)
    (hz : 2 * inner ℝ z x = coordLp p x ^ 2 + coordLp (ENNReal.ofReal q) z ^ 2)
    (h : EuclideanSpace ℝ ι) :
    coordLp (ENNReal.ofReal q) (z+h) ^ 2 ≤ coordLp (ENNReal.ofReal q) z ^ 2 +
      2 * inner ℝ h x + (q-1) * coordLp (ENNReal.ofReal q) h ^ 2 := by
  have eq (u : EuclideanSpace ℝ ι) :
      coordLp (ENNReal.ofReal q) u = powerSize q u.ofLp :=
    (power_piLp (by linarith : 1 ≤ q) u.ofLp).symm
  let f (t : ℝ) := (powerSize q (z.ofLp + t • h.ofLp))^2 - t * (2 * inner ℝ h x)
  have hm : IsMinOn f Set.univ 0 := by
    intro t _
    have ht := coord_square_pairing p _ hc x (z + t • h)
    rw [eq,WithLp.ofLp_add,WithLp.ofLp_smul,inner_add_left,real_inner_smul_left] at ht
    rw [eq] at hz
    change f 0 ≤ f t
    simp only [f,zero_smul,add_zero,zero_mul,sub_zero]
    linarith only [ht,hz]
  have hd : HasDerivAt f (squareSlope q z.ofLp h.ofLp - 2 * inner ℝ h x) 0 := by
    simpa only [zero_smul,add_zero,one_mul] using
      (line_curvature hq z.ofLp h.ofLp 0).1.sub
        ((hasDerivAt_id' (0:ℝ)).mul_const (2 * inner ℝ h x))
  have he := (hm.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
  rw [eq,eq,eq,WithLp.ofLp_add]
  linarith only [he,power_upper hq z.ofLp h.ofLp]

end BanditRL.OnlineConvex
