import BanditRLProof.OnlineBoxResponse

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 45–48.
Relate the scalar update on a closed interval to the existing projected OSD trajectory. The squared slope sum is its exact energy.
-/

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineAdaGrad

def axisDomain (a b : ℝ) (leAB : a ≤ b) : OnlineGradientDescent.Domain ℝ where
  carrier := Icc a b
  nonempty := ⟨a,le_rfl,leAB⟩
  closed := isClosed_Icc
  convex := convex_Icc _ _

theorem axis_projection (a b : ℝ) (leAB : a ≤ b) (z : ℝ) :
    OnlineGradientDescent.project (axisDomain a b leAB) z = max (min z b) a := by
  rcases le_total b z with h | h
  · rw [min_eq_right h,max_eq_left leAB]
    apply OnlineGradientDescent.project_eq_of_variational (axisDomain a b leAB) z b ⟨leAB,le_rfl⟩
    intro w hw
    change (w-b)*(z-b) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2) (sub_nonneg.mpr h)
  rw [min_eq_left h]
  rcases le_total a z with e | e
  · rw [max_eq_left e]
    apply OnlineGradientDescent.project_eq_of_variational (axisDomain a b leAB) z z ⟨e,h⟩
    intro w _
    simp
  rw [max_eq_right e]
  apply OnlineGradientDescent.project_eq_of_variational (axisDomain a b leAB) z a ⟨le_rfl,leAB⟩
  intro w hw
  change (w-a)*(z-a) ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.1) (sub_nonpos.mpr e)

theorem axis_energy (a b : ℝ) (leAB : a ≤ b) (r : ℕ → ℝ) (x : ℝ) (T : ℕ) :
    OnlineAdaptiveOSD.energy (axisDomain a b leAB)
      (Real.sqrt 2 / 2) (b-a) (fun j z => ((r j * z : ℝ) : EReal)) x (fun j _ _ _ => r j) T =
      ∑ j ∈ range T, (r j)^2 := by
  rw [OnlineAdaptiveOSD.energy_eq_sum]
  simp [OnlineAdaptiveOSD.selected,Real.norm_eq_abs,sq_abs]

theorem axis_path_eq (a b : ℝ) (leAB : a ≤ b) (r : ℕ → ℝ) (x : ℝ) (z : ℕ → ℝ)
    (hz : z 0 = x) (hs : ∀ t, z (t+1) =
      if r t = 0 then z t else max (min (z t - axisRate a b r t * r t) b) a)
    (t : ℕ) :
    z t = OnlineAdaptiveOSD.output (axisDomain a b leAB)
      (Real.sqrt 2 / 2) (b-a) (fun j z => ((r j * z : ℝ) : EReal)) x (fun j _ _ _ => r j) t := by
  induction t with
  | zero => exact hz
  | succ t ih =>
    rw [hs t,OnlineAdaptiveOSD.output_succ,OnlineAdaptiveOSD.eta_eq_energy,axis_energy,
      axis_projection,← ih]
    simp only [OnlineAdaptiveOSD.selected,smul_eq_mul]
    have he : axisRate a b r t =
        Real.sqrt 2 / 2 * (b-a) / Real.sqrt (∑ j ∈ range (t+1), (r j)^2) := by
      rw [axisRate]
      ring
    rw [he]

end BanditRL.OnlineAdaGrad
