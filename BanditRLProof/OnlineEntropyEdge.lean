import BanditRLProof.OnlineEntropyKLBoundary
import BanditRLProof.OnlineGammaSimplexBasic
/-!
Orabona v10, Lemma 6.33 and Remark 6.34 (printed pp. 80-81).
Extend the unit-weight lower bound to a nonnegative comparator.
Show unbounded divergence at each vertex when there are at least two actions.
-/

open Set Finset BanditRL.OnlineGamma
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

section
theorem continuous_first {d : ℕ} (y : Fin d → ℝ) :
    Continuous (fun x => finiteKL x y) := by
  unfold finiteKL
  apply continuous_finset_sum
  intro i _
  by_cases h : y i = 0
  · simp [h]
    exact continuous_const
  have he : (fun x : Fin d → ℝ => x i * Real.log (x i / y i)) =
      fun x => x i * Real.log (x i) - x i * Real.log (y i) := by
    funext x
    by_cases hx : x i = 0
    · simp [hx]
    rw [Real.log_div hx h,mul_sub]
  rw [he]
  exact (Real.continuous_mul_log.comp (continuous_apply i)).sub
    ((continuous_apply i).mul continuous_const)

theorem boundary_lower {d : ℕ} (x y : Fin d → ℝ) (hx : x ∈ nonnegativeMassSimplex d 1)
    (hy : ∀ i, 0 < y i) (sy : (∑ i, y i) = 1) :
    (∑ i, |x i - y i|)^2 / 2 ≤ finiteKL x y := by
  let p (t : ℝ) (i : Fin d) := (1-t)*x i+t*y i
  have hp : Continuous p := by unfold p; fun_prop
  have hleft : Continuous (fun t => (∑ i, |p t i - y i|)^2 / 2) := by
    unfold p
    fun_prop
  have hright := (continuous_first y).comp hp
  have h := isClosed_le hleft hright
  have hs : Set.Ioo (0:ℝ) 1 ⊆
      {t | (∑ i, |p t i - y i|)^2 / 2 ≤ finiteKL (p t) y} := by
    intro t ht
    apply interior_lower_bound _ y _ hy _ sy
    · intro i
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hx.1 i))
        (mul_pos ht.1 (hy i))
    · simp only [p,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,sy]
      ring
  have hz := closure_minimal hs h
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hz
  have he := hz (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
  simpa [p,Function.comp_def] using he
end

section
theorem vertex_mass {d : ℕ} (j : Fin d) :
    massSimplexVertex (n := d) 1 j ∈ nonnegativeMassSimplex d 1 := by
  constructor
  · intro i
    by_cases h : i = j <;> simp [massSimplexVertex,Pi.single_apply,h]
  · simp [massSimplexVertex,Pi.single_apply]

theorem vertex_value {d : ℕ} (j : Fin d) (y : Fin d → ℝ)
    (hy : ∀ i, 0 < y i) (sy : (∑ i, y i) = 1) :
    divergence (massSimplexVertex (n := d) 1 j) y = -Real.log (y j) := by
  rw [simplex_identity _ _ (vertex_mass j).1 hy (vertex_mass j).2 sy,finiteKL,
    Finset.sum_eq_single j]
  · simp [massSimplexVertex,one_div]
  · intro i _ hi
    simp [massSimplexVertex,hi]
  · simp

theorem small_mass {d : ℕ} (hd : 2 ≤ d) (j : Fin d) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    ∃ y : Fin d → ℝ, (∀ i, 0 < y i) ∧ (∑ i, y i) = 1 ∧ y j ≤ t := by
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : (0:ℝ) < d := by linarith
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨k,hk⟩ := exists_ne j
  let e := massSimplexVertex (n := d) 1 k
  refine ⟨fun i => t / d + (1-t)*e i,?_,?_,?_⟩
  · intro i
    exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr ht'.le) ((vertex_mass k).1 i))
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,show ∑ i, e i = 1 from (vertex_mass k).2]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  · simpa [e,massSimplexVertex,Pi.single_apply,Ne.symm hk] using div_le_self ht.le hn
end

section
theorem closed_comparator :
  ∀ {d : ℕ} (x y : Fin d → ℝ), x ∈ nonnegativeMassSimplex d 1 →
    (∀ i, 0 < y i) → (∑ i, y i) = 1 →
    (∑ i, |x i - y i|)^2 / 2 ≤ finiteKL x y ∧
      (finiteKL x y = 0 ↔ x = y) := by
  intro d x y hx hy sy
  have h := boundary_lower x y hx hy sy
  refine ⟨h,?_,?_⟩
  · intro hz
    rw [hz] at h
    have he : ∑ i, |x i - y i| = 0 := by nlinarith
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j - y j))).mp he i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  · rintro rfl
    unfold finiteKL
    exact Finset.sum_eq_zero fun i _ => by rw [div_self (hy i).ne',Real.log_one,mul_zero]

theorem arbitrary_diameter :
  ∀ {d : ℕ}, 2 ≤ d → ∀ (j : Fin d) (M : ℝ),
    ∃ y : Fin d → ℝ, (∀ i, 0 < y i) ∧ (∑ i, y i) = 1 ∧
      massSimplexVertex (n := d) 1 j ∈ nonnegativeMassSimplex d 1 ∧
      M < divergence (massSimplexVertex (n := d) 1 j) y := by
  intro d hd j M
  let t := Real.exp (-(|M|+1))
  have ht : t < 1 := Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg M])
  obtain ⟨y,hy,sy,hj⟩ := small_mass hd j t (Real.exp_pos _) ht
  refine ⟨y,hy,sy,vertex_mass j,?_⟩
  rw [vertex_value j y hy sy]
  have h := Real.log_le_log (hy j) hj
  unfold t at h
  rw [Real.log_exp] at h
  linarith [le_abs_self M]

theorem singleton_diameter :
  ∀ x y : Fin 1 → ℝ, x ∈ nonnegativeMassSimplex 1 1 →
    y ∈ nonnegativeMassSimplex 1 1 → divergence x y = 0 := by
  intro x y hx hy
  have he : x = y := by
    funext i
    fin_cases i
    simpa using hx.2.trans hy.2.symm
  rw [he,divergence,sub_self,sub_self,map_zero,sub_zero]
end

end BanditRL.OnlineEntropy.KLBoundary
