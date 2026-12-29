import BanditRLProof.OnlineScaledVertex

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 88.
Choose a single rate and derive the simultaneous regret bound for all experts.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

def scaleRate (T : ℕ) (a : ℝ) : ℝ :=
  1 / (5 + Real.sqrt (T : ℝ) / Real.sqrt a)

theorem scale_rate (T : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < scaleRate T a ∧ scaleRate T a ≤ 1/5 := by
  have hr := div_nonneg (Real.sqrt_nonneg (T : ℝ)) (Real.sqrt_pos.2 ha).le
  have hd : 0 < 5 + Real.sqrt (T : ℝ) / Real.sqrt a := by linarith
  exact ⟨one_div_pos.mpr hd,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem scale_tradeoff (T : ℕ) {a : ℝ} (ha : 0 < a) :
    a / scaleRate T a + scaleRate T a * T ≤ 2 * Real.sqrt ((T:ℝ) * a) + 5 * a := by
  let t := Real.sqrt (T : ℝ)
  let u := Real.sqrt a
  have hu : 0 < u := Real.sqrt_pos.2 ha
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha.le
  have ht2 : t ^ 2 = (T : ℝ) := Real.sq_sqrt (by positivity)
  have hd : 0 < 5 + t / u := by positivity
  have eq : a / scaleRate T a = 5 * a + t * u := by
    change a / (1 / (5 + t / u)) = _
    rw [one_div,div_inv_eq_mul,← hu2]
    field_simp
  have le : scaleRate T a * (T : ℝ) ≤ t * u := by
    change 1 / (5 + t / u) * (T : ℝ) ≤ t * u
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hd,← ht2]
    calc
      t ^ 2 = t * u * (t / u) := by field_simp
      _ ≤ t * u * (5 + t / u) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht hu.le)
  rw [Real.sqrt_mul (by positivity),eq]
  change 5 * a + t * u + _ ≤ 2 * (t * u) + 5 * a
  linarith only [le]

theorem scale_tuned_exists {d : ℕ} {c : Fin d → ℝ} (m : Fin d)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i)
    (T : ℕ) (g : ℕ → Fin d → ℝ) (hg : ∀ t < T, ∀ i, |g t i| ≤ c i) :
    ∃ x, x 0 = scaleSeed c m ∧ scalePlay (scaleRate T (1 + Real.log ((∑ k, c k) / c m))) c g x T := by
  obtain ⟨hs,hx,hw⟩ := scale_seed_valid m hc hm
  have ha := add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 by norm_num) (Real.log_nonneg hw)
  exact scale_run_exists g T (scale_rate T ha).1 hc hs (fun i => (hx i).1.trans_le (hx i).2) hg

theorem scale_tuned_regret {d T : ℕ} {c : Fin d → ℝ} {g x : ℕ → Fin d → ℝ}
    (m : Fin d) (hm : ∀ i, c m ≤ c i) (hs : x 0 = scaleSeed c m)
    (run : scalePlay (scaleRate T (1 + Real.log ((∑ k, c k) / c m))) c g x T) (j : Fin d) :
    (∑ t ∈ range T, ((∑ i, g t i * x t i) - g t j)) ≤
      2 * c j * Real.sqrt ((T : ℝ) * (1 + Real.log ((∑ k, c k) / c m))) +
      5 * c j * (1 + Real.log ((∑ k, c k) / c m)) := by
  let a := 1 + Real.log ((∑ k, c k) / c m)
  let η := scaleRate T a
  have hc := run.2.1
  have hw := (scale_seed_valid m hc hm).2.2
  have ha : 0 < a := add_pos_of_pos_of_nonneg (by norm_num) (Real.log_nonneg hw)
  have hη : 0 < η := (scale_rate T ha).1
  have hD := scale_seed_divergence m hc hm j
  have hsq : (∑ t ∈ range T, ∑ i, massSimplexVertex 1 j i * g t i ^ 2 / c i) ≤
      (T : ℝ) * c j := by
    calc
      _ ≤ ∑ _t ∈ range T, c j := by
        exact sum_le_sum fun t ht => scale_vertex_square j hc
          (run.2.2.2.2 t (mem_range.mp ht)).1
      _ = _ := by simp
  have he (t : ℕ) : ((∑ i, g t i * x t i) - g t j) =
      ∑ i, g t i * (x t i - massSimplexVertex 1 j i) := by
    simp only [mul_sub,sum_sub_distrib]
    congr 1
    simp [massSimplexVertex,Pi.single_apply,mul_ite]
  simp_rw [he]
  apply (scale_play_regret run (scale_rate T ha).2 _ (KLBoundary.vertex_mass j)).trans
  rw [hs]
  calc
    _ ≤ c j * a / η + η * ((T:ℝ) * c j) :=
      add_le_add (div_le_div_of_nonneg_right hD hη.le) (mul_le_mul_of_nonneg_left hsq hη.le)
    _ = c j * (a / η + η * (T : ℝ)) := by ring
    _ ≤ c j * (2 * Real.sqrt ((T:ℝ) * a) + 5 * a) :=
      mul_le_mul_of_nonneg_left (scale_tradeoff T ha) (hc j).le
    _ = _ := by unfold a; ring

end BanditRL.OnlineEntropy
