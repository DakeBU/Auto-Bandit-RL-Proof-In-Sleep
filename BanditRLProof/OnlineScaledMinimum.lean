import BanditRLProof.OnlineScaledComparison

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 86–87, with the base domain on pp. 63–64.
Find the common multiplier and prove the update has one positive minimizer.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

def scaleStep {d : ℕ} (η : ℝ) (c g x y : Fin d → ℝ) : Prop :=
  y ∈ nonnegativeMassSimplex d 1 ∧
  ∀ u ∈ nonnegativeMassSimplex d 1,
    divergence (weightedEntropy c) y x + η * (∑ i, scaledFee η (c i) (g i) * y i) ≤
      divergence (weightedEntropy c) u x + η * (∑ i, scaledFee η (c i) (g i) * u i)

theorem scale_normalizer {d : ℕ} (η : ℝ) (c g x : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (hxs : x ∈ nonnegativeMassSimplex d 1) (hx : ∀ i, 0 < x i) :
    ∃ y ∈ nonnegativeMassSimplex d 1, (∀ i, 0 < y i) ∧
      ∃ r : ℝ, ∀ i, c i * Real.log (y i / x i) + η * scaledFee η (c i) (g i) = r := by
  let b := fun i => η * scaledFee η (c i) (g i)
  let B := ∑ i, |b i|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hba (i) : -B ≤ b i ∧ b i ≤ B :=
    abs_le.mp (single_le_sum (fun j _ => abs_nonneg (b j)) (mem_univ i))
  let f := fun (r : ℝ) i => x i * Real.exp ((r - b i) / c i)
  let F := fun r => ∑ i, f r i
  have hF : Continuous F := by
    unfold F f
    fun_prop
  have hlo : F (-B) ≤ 1 := by
    refine (sum_le_sum fun i _ => ?_).trans hxs.2.le
    apply mul_le_of_le_one_right (hx i).le
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hba i).1) (hc i).le)
  have hhi : 1 ≤ F B := by
    refine hxs.2.ge.trans (sum_le_sum fun i _ => ?_)
    apply le_mul_of_one_le_right (hx i).le
    exact Real.one_le_exp_iff.mpr
      (div_nonneg (sub_nonneg.mpr (hba i).2) (hc i).le)
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (neg_le_self hB) hF.continuousOn
    (show (1:ℝ) ∈ Set.Icc (F (-B)) (F B) from ⟨hlo,hhi⟩)
  have hp (i) : 0 < f r i := mul_pos (hx i) (Real.exp_pos _)
  refine ⟨f r,⟨fun i => (hp i).le,hr⟩,hp,r,fun i => ?_⟩
  dsimp only [f,b]
  rw [mul_div_cancel_left₀ _ (hx i).ne',Real.log_exp]
  have hci := hc i
  field_simp
  ring

theorem scale_step_exact {d : ℕ} (η : ℝ) (c g x y : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (hxs : x ∈ nonnegativeMassSimplex d 1) (hx : ∀ i, 0 < x i) :
    scaleStep η c g x y ↔
      y ∈ nonnegativeMassSimplex d 1 ∧ (∀ i, 0 < y i) ∧
      ∃ r : ℝ, ∀ i, c i * Real.log (y i / x i) + η * scaledFee η (c i) (g i) = r := by
  constructor
  · intro step
    obtain ⟨z,hzs,hz,r,hr⟩ := scale_normalizer η c g x hc hxs hx
    have h := step.2 z hzs
    rw [scale_compare hx hz hzs hr y step.1] at h
    have ht := scale_strict hc step.1.1 hz
    have e := ht.2.mp (le_antisymm (by linarith only [h]) ht.1)
    rw [e]
    exact ⟨hzs,hz,r,hr⟩
  · rintro ⟨hys,hy,r,hr⟩
    refine ⟨hys,fun u hu => ?_⟩
    rw [scale_compare hx hy hys hr u hu]
    exact le_add_of_nonneg_right (scale_strict hc hu.1 hy).1

theorem scale_step_unique {d : ℕ} (η : ℝ) (c g x : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (hxs : x ∈ nonnegativeMassSimplex d 1) (hx : ∀ i, 0 < x i) :
    ∃! y, scaleStep η c g x y := by
  obtain ⟨z,hzs,hz,r,hr⟩ := scale_normalizer η c g x hc hxs hx
  refine ⟨z,(scale_step_exact η c g x z hc hxs hx).2 ⟨hzs,hz,r,hr⟩,?_⟩
  intro y step
  have h := step.2 z hzs
  rw [scale_compare hx hz hzs hr y step.1] at h
  obtain ⟨hn,he⟩ := scale_strict hc step.1.1 hz
  exact he.mp (le_antisymm (by linarith only [h]) hn)

end BanditRL.OnlineEntropy
