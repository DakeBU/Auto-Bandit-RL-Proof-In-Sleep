import BanditRLProof.RL.TableTransition
import BanditRLProof.RL.ValueDeviation
import BanditRLProof.RL.BernsteinRadius

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80-81.
Bound the error in one estimated successor probability at a fixed positive visit count.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def coordinateRadius (p L : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt (p * L / ((n:ℝ)+1)) + 4 * L / ((n:ℝ)+1)

theorem hit_stats {S : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin S)) [IsProbabilityMeasure ν] (X : Ω → Fin S)
    (hm : Measurable X) (hp : μ.map X = ν) (z : Fin S) :
    let Y := fun ω => if X ω = z then (1:ℝ) else 0
    Measurable Y ∧ (∫ ω, Y ω ∂μ) = ν.real {z} ∧ variance Y μ ≤ ν.real {z} ∧
      ∀ ω, |Y ω - ν.real {z}| ≤ 1 := by
  intro Y
  let f := fun u : Fin S => if u = z then (1:ℝ) else 0
  have mf : Measurable f := measurable_of_countable f
  have my : Measurable Y := mf.comp hm
  have pp : ν.real {z} ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := ν) (Set.subset_univ ({z} : Set (Fin S))))
  have pm : 0 ≤ ν.real {z} := measureReal_nonneg
  have ee : (∫ ω, Y ω ∂μ) = ν.real {z} := by
    change (∫ ω, f (X ω) ∂μ) = _
    rw [← integral_map hm.aemeasurable mf.aestronglyMeasurable,hp,
      integral_fintype Integrable.of_finite]
    simp [f,smul_eq_mul]
  refine ⟨my,ee,?_,?_⟩
  · have id2 : Y^2 = Y := by
      funext ω
      simp [Y,Pi.pow_apply]
    exact (variance_le_expectation_sq my.aestronglyMeasurable).trans (by rw [id2,ee])
  · intro ω
    unfold Y
    split <;> rw [abs_le] <;> constructor <;> linarith

theorem hit_tail {S n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin S)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Fin S)
    (hn : 0 < n) (hm : ∀ i < n, Measurable (X i))
    (hi : iIndepFun (fun i : Fin n => X i.val) μ) (hp : ∀ i < n, μ.map (X i) = ν)
    (z : Fin S) (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    let p := ν.real {z}
    let L := Real.log (2/d)
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧
      ∀ ω ∈ E, |streamWeight (fun i => X i ω) n z - p| ≤
        Real.sqrt (2*p*L/n) + 2*L/(3*n) := by
  intro p L
  let f := fun u : Fin S => if u = z then (1:ℝ) else 0
  let Y := fun (i : Fin n) (ω : Ω) => f (X i.val ω)
  have hy : iIndepFun Y μ :=
    hi.comp (fun _ => f) (fun _ => measurable_of_countable f)
  have stat (i : Fin n) := hit_stats μ ν (X i.val) (hm i i.isLt) (hp i i.isLt) z
  have pp : 0 ≤ p := measureReal_nonneg
  let Z := fun ω => (∑ i, Y i ω) / n
  have mz : Measurable Z := (Finset.measurable_fun_sum _ (fun i _ =>
    show Measurable (Y i) from (stat i).1)).div_const _
  have b := bernstein_radius μ n hn Y 1 (Real.sqrt p) p (by norm_num) hy
    (fun i => (stat i).1) (fun i => (stat i).2.1)
    (fun i => (stat i).2.2.1.trans_eq (Real.sq_sqrt pp).symm)
    (fun i => Filter.Eventually.of_forall (stat i).2.2.2) d hd hu
  rw [Real.sq_sqrt pp,mul_one] at b
  refine ⟨{ω | |Z ω - p| ≤ Real.sqrt (2*p*L/n) + 2*L/(3*n)},
    measurableSet_le (mz.sub_const _).abs measurable_const,b,?_⟩
  intro ω hw
  have eq : streamWeight (fun i => X i ω) n z = Z ω := by
    unfold streamWeight
    rw [← Fin.sum_univ_eq_sum_range (fun i => if X i ω = z then (1:ℝ) else 0)]
  rw [eq]
  exact hw

theorem coordinate_loosen (p L : ℝ) (n : ℕ) (hp : 0 ≤ p) (hl : 0 ≤ L) (hn : 0 < n) :
    Real.sqrt (2*p*L/n) + 2*L/(3*n) ≤ coordinateRadius p L n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  unfold coordinateRadius
  apply add_le_add
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hp hl) (sub_nonneg.mpr h)]
  · field_simp
    nlinarith

theorem coordinate_prefix {S n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin S)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Fin S)
    (hn : 0 < n) (hm : ∀ i < n, Measurable (X i))
    (hi : iIndepFun (fun i : Fin n => X i.val) μ) (hp : ∀ i < n, μ.map (X i) = ν)
    (z : Fin S) (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧
      ∀ ω ∈ E, |streamWeight (fun i => X i ω) n z - ν.real {z}| ≤
        coordinateRadius (ν.real {z}) (Real.log (2/d)) n := by
  obtain ⟨E,hE,hb,he⟩ := hit_tail μ ν X hn hm hi hp z d hd hu
  have hl : 0 ≤ Real.log (2/d) := Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith))
  exact ⟨E,hE,hb,fun ω hw => (he ω hw).trans
    (coordinate_loosen _ _ _ measureReal_nonneg hl hn)⟩

end BanditRLProof.RL.TabularExploration
