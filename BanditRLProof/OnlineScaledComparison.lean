import BanditRLProof.OnlineScaledFee

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 86–87, with the base domain on pp. 63–64.
Compare the shifted objectives exactly even at a boundary comparator.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

theorem scale_formula {d : ℕ} (c u x : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 < x i) :
    DifferentiableAt ℝ (weightedEntropy c) x ∧
    divergence (weightedEntropy c) u x =
      ∑ i, c i * (u i * Real.log (u i / x i) - u i + x i) := by
  obtain ⟨hd,hf⟩ := weightedEntropy_differential c x hx
  refine ⟨hd,?_⟩
  rw [divergence,hf]
  simp only [Pi.sub_apply,weightedEntropy,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hu i).eq_or_lt with hi|hi
  · rw [← hi]; ring
  · rw [Real.log_div hi.ne' (hx i).ne']; ring

theorem scale_strict {d : ℕ} {c u x : Fin d → ℝ}
    (hc : ∀ i, 0 < c i) (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 < x i) :
    0 ≤ divergence (weightedEntropy c) u x ∧
    (divergence (weightedEntropy c) u x = 0 ↔ u = x) := by
  have hn (i : Fin d) : 0 ≤ c i * (u i * Real.log (u i / x i) - u i + x i) := by
    by_cases h : u i = x i
    · simp [h,div_self (hx i).ne']
    exact (mul_pos (hc i) (KLBoundary.atom_positive _ _ (hu i) (hx i) h)).le
  refine ⟨?_,?_,?_⟩
  · rw [(scale_formula c u x hu hx).2]
    exact sum_nonneg fun i _ => hn i
  · intro h
    rw [(scale_formula c u x hu hx).2] at h
    funext i
    by_contra hne
    exact (mul_pos (hc i) (KLBoundary.atom_positive _ _ (hu i) (hx i) hne)).ne'
      ((sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp h i (mem_univ i))
  · rintro rfl
    exact divergence_self _ _

theorem scale_compare {d : ℕ} {η r : ℝ} {c g x y : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hys : y ∈ nonnegativeMassSimplex d 1)
    (hb : ∀ i, c i * Real.log (y i / x i) + η * scaledFee η (c i) (g i) = r)
    (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    divergence (weightedEntropy c) u x + η * (∑ i, scaledFee η (c i) (g i) * u i) =
      divergence (weightedEntropy c) y x + η * (∑ i, scaledFee η (c i) (g i) * y i) +
      divergence (weightedEntropy c) u y := by
  have hs : (∑ i, (c i * Real.log (y i / x i) + η * scaledFee η (c i) (g i)) *
      (u i - y i)) = 0 := by
    simp_rw [hb]
    rw [← mul_sum,sum_sub_distrib,hu.2,hys.2,sub_self,mul_zero]
  rw [← add_zero (divergence (weightedEntropy c) y x + _ + _),← hs]
  rw [divergence,divergence,divergence,
    (weightedEntropy_differential c x hx).2,(weightedEntropy_differential c x hx).2,
    (weightedEntropy_differential c y hy).2]
  simp only [weightedEntropy,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hy i).ne' (hx i).ne']
  ring

end BanditRL.OnlineEntropy
