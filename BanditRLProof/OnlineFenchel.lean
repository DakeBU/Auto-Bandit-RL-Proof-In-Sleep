/-
Orabona, arXiv:1912.13213v10, Definition 6.12 and Theorem 13.5.
Only the biconjugation clause of Theorem 6.13 on proper closed convex
inputs is proved here. Closed epigraph separation handles infinite values
without assuming a subgradient or finiteness at the evaluation point.
-/
import BanditRLProof.OnlineClosedProper
import BanditRLProof.OnlineConvexMinorant
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

open Finset
namespace BanditRL.OnlineConvex
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 6.12. The supremum includes the entire space. -/
def fenchelConjugate (f : E → EReal) (u : E) : EReal :=
  ⨆ x : E, (inner ℝ u x : EReal) - f x

private theorem pairing_sub_swap (a : ℝ) (b c : EReal) :
    (a : EReal) - b ≤ c ↔ (a : EReal) - c ≤ b := by
  cases b <;> cases c <;>
    simp [EReal.sub_bot (EReal.coe_ne_bot a), EReal.sub_top, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

/-- Separate any point strictly below the epigraph, including over a point
outside the domain where the separating plane can be vertical. -/
private theorem strict_affine_minorant [FiniteDimensional ℝ E] (f : E → EReal)
    (hp : SourceProper f) (hc : SourceClosed f) (hv : IsConvexExtended f)
    (x : E) (r : ℝ) (hr : (r : EReal) < f x) :
    ∃ (a : E →L[ℝ] ℝ) (b : ℝ), r < a x + b ∧
      ∀ y : E, ∀ s : ℝ, f y ≤ (s : EReal) → a y + b ≤ s := by
  have hclosed : IsClosed (realEpigraph f) := by
    have hcont : Continuous (fun p : E × ℝ => (p.1, (p.2 : EReal))) :=
      continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
    exact ((sourceClosed_iff_lowerSemicontinuous f).mp hc).isClosed_epigraph.preimage hcont
  obtain ⟨L, c, hlt, hgt⟩ := geometric_hahn_banach_point_closed
    (show Convex ℝ (realEpigraph f) from hv) hclosed
    (show (x, r) ∉ realEpigraph f from not_le.mpr hr)
  let A := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let m := L (0, 1)
  have decomp (y : E) (s : ℝ) : L (y, s) = A y + s * m := by
    calc
      _ = L ((y, (0 : ℝ)) + s • ((0 : E), (1 : ℝ))) := by simp
      _ = _ := by rw [map_add, map_smul]; rfl
  rw [decomp] at hlt
  have above (y : E) (s : ℝ) (hs : f y ≤ (s : EReal)) : c < A y + s * m :=
    (decomp y s) ▸ hgt (y, s) hs
  obtain ⟨z, t, ht⟩ := hp.2
  have hm : 0 ≤ m := by
    by_contra! hneg
    let k := (A z + t * m - c) / (-m)
    have hk : 0 < k := div_pos (sub_pos.mpr (above z t ht.le)) (neg_pos.mpr hneg)
    have eq : k * (-m) = A z + t * m - c := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hneg))
    have hz := above z (t + k) (ht.le.trans (EReal.coe_le_coe_iff.mpr (by linarith)))
    linarith
  rcases hm.eq_or_lt with he | hpos
  · -- A vertical separator only controls the domain. Tilt an existing minorant.
    rw [← he, mul_zero, add_zero] at hlt
    have hdom : (effectiveDomain f).Nonempty :=
      ⟨z, show f z < ⊤ by rw [ht]; exact EReal.coe_lt_top _⟩
    obtain ⟨a, b, hab⟩ := convex_affine_minorant f hp.1 hv hdom
    let k := (|r - (a x + b)| + 1) / (c - A x)
    have hcx := sub_pos.mpr hlt
    have hk : 0 < k := div_pos (by positivity) hcx
    have hke : k * (c - A x) = |r - (a x + b)| + 1 := div_mul_cancel₀ _ hcx.ne'
    refine ⟨a - k • A, b + k * c, ?_, ?_⟩
    · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      linarith [le_abs_self (r - (a x + b))]
    · intro y s hs
      have hy := above y s hs
      rw [← he, mul_zero, add_zero] at hy
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      linarith [mul_lt_mul_of_pos_left hy hk, EReal.coe_le_coe_iff.mp ((hab y).trans hs)]
  · refine ⟨(-m⁻¹) • A, c / m, ?_, ?_⟩
    · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · intro y s hs
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp
      linarith [above y s hs]

/-- Proper closed convex recovery, including points with value positive infinity. -/
theorem fenchel_biconjugate [FiniteDimensional ℝ E] (f : E → EReal)
    (hp : SourceProper f) (hc : SourceClosed f) (hv : IsConvexExtended f) (x : E) :
    fenchelConjugate (fenchelConjugate f) x = f x := by
  apply le_antisymm
  · refine iSup_le fun u => (pairing_sub_swap _ _ _).mpr ?_
    rw [real_inner_comm]
    exact le_iSup (fun y => (inner ℝ u y : EReal) - f y) x
  · by_contra! hlt
    obtain ⟨r, hlow, hr⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨a, b, hx, hall⟩ := strict_affine_minorant f hp hc hv x r hr
    let u := (InnerProductSpace.toDual ℝ E).symm a
    have hu (y : E) : inner ℝ u y = a y := InnerProductSpace.toDual_symm_apply
    have hstar : fenchelConjugate f u ≤ ((-b : ℝ) : EReal) := by
      refine iSup_le fun y => (pairing_sub_swap _ _ _).mpr ?_
      rw [hu, ← EReal.coe_sub, sub_neg_eq_add]
      by_cases hy : f y = ⊤
      · rw [hy]; exact le_top
      have he := EReal.coe_toReal hy (hp.1 y)
      exact (EReal.coe_le_coe_iff.mpr (hall y _ he.ge)).trans he.le
    have hx' : (r : EReal) < (inner ℝ x u : EReal) - ((-b : ℝ) : EReal) := by
      rw [real_inner_comm, hu, ← EReal.coe_sub, sub_neg_eq_add]
      exact EReal.coe_lt_coe_iff.mpr hx
    exact hlow.not_ge ((hx'.le.trans (EReal.sub_le_sub le_rfl hstar)).trans
      (le_iSup (fun v => (inner ℝ x v : EReal) - fenchelConjugate f v) u))

/-- Theorem 13.5. The comparator inequalities must hold simultaneously. -/
theorem regret_reward_iff [FiniteDimensional ℝ E] (f : E → EReal)
    (hp : SourceProper f) (hc : SourceClosed f) (hv : IsConvexExtended f)
    (x g : ℕ → E) (T : ℕ) :
    f (-(∑ t ∈ range T, g t)) ≤ ((-(∑ t ∈ range T, inner ℝ (g t) (x t)) : ℝ) : EReal) ↔
    ∀ u : E, ((∑ t ∈ range T, inner ℝ (g t) (x t - u) : ℝ) : EReal) ≤ fenchelConjugate f u := by
  let z := -(∑ t ∈ range T, g t)
  let R := -(∑ t ∈ range T, inner ℝ (g t) (x t))
  have eq (u : E) :
      (∑ t ∈ range T, inner ℝ (g t) (x t - u) : ℝ) = inner ℝ z u - R := by
    simp only [z, R, inner_sub_right, sum_sub_distrib, inner_neg_left, sum_inner]
    ring
  constructor
  · intro h u
    rw [eq, EReal.coe_sub, real_inner_comm]
    exact (EReal.sub_le_sub le_rfl h).trans
      (le_iSup (fun y => (inner ℝ u y : EReal) - f y) z)
  · intro h
    change f z ≤ (R : EReal)
    rw [← fenchel_biconjugate f hp hc hv z]
    refine iSup_le fun u => (pairing_sub_swap _ _ _).mpr ?_
    rw [← EReal.coe_sub, ← eq]
    exact h u

end
end BanditRL.OnlineConvex
