import BanditRLProof.OnlineHalfSquare

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 4.4–4.5 and Figure 4.1, pp. 36–37.
Example 4.5. Adding the absolute value and two half squares gives modulus two. Subtracting the square recovers the differentiability criterion for the absolute value.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

theorem absolute_curvature :
    normCurvature (fun z : ℝ => ‖z‖) (fun z => ((|z| : ℝ) : EReal)) univ 0 := by
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  have hf : SourceProper (fun z : ℝ => ((|z| : ℝ) : EReal)) :=
    ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : univ ⊆ effectiveDomain (fun z : ℝ => ((|z| : ℝ) : EReal)) :=
    fun _ _ => EReal.coe_lt_top _
  apply (curvature_real_iff hp hf le_rfl hd convex_univ).mpr
  intro x hx y hy a ha hb
  have h := (shifted_absolute_convex_differentiable_iff 0).1.2 hx hy
    ha.le (sub_nonneg.mpr hb.le) (by ring)
  simpa using h

theorem example_4_5 :
    normCurvature (fun z : ℝ => ‖z‖) (fun z : ℝ => ((|z| + z^2 : ℝ) : EReal)) univ 2 := by
  have h := example_4_4 (E := ℝ)
  have hs := theorem_4_6 univ_nonempty absolute_curvature (theorem_4_6 univ_nonempty h h)
  have he (z : ℝ) : ‖z‖^2 / 2 + ‖z‖^2 / 2 = z^2 := by
    rw [Real.norm_eq_abs,sq_abs]
    ring
  norm_num only [zero_add,one_add_one_eq_two,← EReal.coe_add,he] at hs
  exact hs

theorem kink_exact (x : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ => |z| + z^2) x ↔ x ≠ 0 := by
  have ha := (shifted_absolute_convex_differentiable_iff 0).2 x
  simp only [sub_zero] at ha
  have hs : DifferentiableAt ℝ (fun z : ℝ => z^2) x := (hasDerivAt_pow 2 x).differentiableAt
  constructor
  · intro h
    apply ha.mp
    have e : ((fun z : ℝ => |z| + z^2) - (fun z : ℝ => z^2)) = fun z => |z| := by
      funext z
      simp
    rw [← e]
    exact h.sub hs
  · exact fun h => (ha.mpr h).add hs

end BanditRL.OnlineConvex
