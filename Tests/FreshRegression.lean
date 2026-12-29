import BanditRLProof.RL.FreshRegression
open MeasureTheory Matrix BanditRLProof.FixedRegression
namespace Tests.FreshCanary
noncomputable section

abbrev Tape := Fin 16 → Fin 32

noncomputable def law : Measure (Fin 32) :=
  (PMF.uniformOfFintype (Fin 32)).toMeasure

def seen (t : Tape) (s : Fin 32) : ℝ :=
  if s ∈ Finset.univ.image t then 1 else 0

theorem population (t : Tape) : (∫ y, seen t y ∂law) ≤ 1/2 := by
  have hs (i : Fin 32) : law.real {i} = 1/32 := by
    rw [law, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num
  haveI : IsProbabilityMeasure law := by unfold law; infer_instance
  have hi : Integrable (seen t) law :=
    Integrable.of_mem_Icc 0 1 (measurable_of_finite _).aemeasurable
      (Filter.Eventually.of_forall fun y => by unfold seen; split <;> simp)
  rw [integral_fintype hi]
  simp_rw [hs,smul_eq_mul,seen, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  have hc : (Finset.univ.image t).card ≤ 16 :=
    Finset.card_image_le.trans (by simp)
  have hd : ((Finset.univ.image t).card : ℝ) ≤ 16 := by exact_mod_cast hc
  linarith

theorem observed (t : Tape) :
    regStep (fun _ : Unit => fun _ : Fin 1 => (1:ℝ)) (fun _ => 0)
      (fun _ : Fin 16 => ()) (seen t) t = fun _ => 1 := by
  let x := fun _ : Fin 16 => fun _ : Fin 1 => (1:ℝ)
  let y := fun i => (0:ℝ) + seen t (t i)
  have hg : moment x = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [moment, Matrix.smul_apply, Matrix.sum_apply]
    norm_num [x, vecMulVec]
  have hm : IsMinOn (objective x y) Set.univ (fun _ => 1) := by
    intro v _
    change objective x y _ ≤ objective x y v
    have he (i) : y i = 1 := by simp [y, seen]
    simp [objective,he,dotProduct,x]
    positivity
  exact ((fit_iff x y (by decide) (by rw [hg]; exact isUnit_one) _).mp hm).symm

theorem invalid_reuse (t : Tape) :
    ¬ accurate (fun _ : Unit => fun _ : Fin 1 => (1:ℝ)) (fun _ => law) (fun _ => 0)
      (fun _ : Fin 16 => ()) (seen t) t
        ((1:ℝ) * (1/2)^2 * (Real.sqrt 1 + Real.sqrt (2 * Real.log (1 / (1/2))))^2 / 16) := by
  intro he
  specialize he ()
  rw [observed] at he
  norm_num [dotProduct,backup] at he
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hr : Real.sqrt (2 * Real.log 2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hsq : (1 + Real.sqrt (2 * Real.log 2))^2 ≤ (3:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hsq
  nlinarith [population t, sq_nonneg ((∫ y, seen t y ∂law) - 1/2)]

end
end Tests.FreshCanary
