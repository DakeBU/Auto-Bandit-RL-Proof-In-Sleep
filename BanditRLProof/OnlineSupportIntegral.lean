import BanditRLProof.OnlineSupportSlopes

/-!
Orabona, arXiv 1912.13213v10, The countable exception argument in Theorem A.1, p. 291.
Absolute continuity then identifies the integral for any scalar support.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem support_derivative (u v : ℝ → ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hc : ContinuousWithinAt v (Icc 0 1) x) :
    HasDerivAt u (v x) x := by
  have hi := Icc_mem_nhds hx.1 hx.2
  have hv : Tendsto v (𝓝[≠] x) (𝓝 (v x)) :=
    (hc.continuousAt hi).tendsto.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun _ : ℝ => v x) (𝓝[≠] x) (𝓝 (v x)) := tendsto_const_nhds
  have hl := hd.min hv
  have hu := hd.max hv
  rw [min_self] at hl
  rw [max_self] at hu
  have he : ∀ᶠ y in 𝓝[≠] x, min (v x) (v y) ≤ slope u x y ∧
      slope u x y ≤ max (v x) (v y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hi] with y hne hy
    exact support_secant u v h x y ⟨hx.1.le,hx.2.le⟩ hy hne
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (he.mono fun _ a => a.1) (he.mono fun _ a => a.2))

theorem support_exceptions :
  ∀ u v : ℝ → ℝ,
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t) →
    {t ∈ Icc (0:ℝ) 1 | ¬ HasDerivAt u (v t) t}.Countable := by
  intro u v h
  have hc := (support_control u v h).1.countable_not_continuousWithinAt
  refine ((hc.insert 0).insert 1).mono ?_
  rintro x ⟨hx,hx'⟩
  rcases hx.2.eq_or_lt with he | hu
  · exact Or.inl he
  rcases hx.1.eq_or_lt with he | hl
  · exact Or.inr (Or.inl he.symm)
  exact Or.inr (Or.inr ⟨hx,fun h₀ => hx' (support_derivative u v h x ⟨hl,hu⟩ h₀)⟩)

theorem support_integral :
  ∀ u v : ℝ → ℝ,
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t) →
    IntervalIntegrable v volume 0 1 ∧ u 1 - u 0 = ∫ t in (0:ℝ)..1, v t := by
  intro u v h
  obtain ⟨hm,hl⟩ := support_control u v h
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hm hl
  refine ⟨hm.intervalIntegrable,?_⟩
  rw [← hl.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [ae_iff]
  apply measure_mono_null _ ((support_exceptions u v h).measure_zero volume)
  intro x hx
  change ¬(x ∈ uIoc (0:ℝ) 1 → deriv u x = v x) at hx
  rw [uIoc_of_le zero_le_one,Classical.not_imp] at hx
  exact ⟨⟨hx.1.1.le,hx.1.2⟩,fun hd => hx.2 hd.deriv⟩

end BanditRL.OnlineConvex
