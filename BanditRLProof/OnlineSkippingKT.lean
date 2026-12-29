import BanditRLProof.OnlineKTOCO

/-!
Orabona, arXiv:1912.13213v10.
Section 13.8 and Problem 13.4. Compress the feedback before applying the scalar KT theorem.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineConvex
noncomputable section
namespace BanditRL.OnlineKT

section
def ticks (g : ℕ → ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, if g i = 0 then 0 else 1

def tape (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun j => if j = ticks g t then g t else tape g t j

def skipPlay (ε L : ℝ) (g : ℕ → ℝ) (t : ℕ) :=
  ktPredict ε L (tape g t) (ticks g t)
end

section
variable (g : ℕ → ℝ)

theorem ticks_succ (t : ℕ) :
    ticks g (t+1) = ticks g t + if g t = 0 then 0 else 1 := by
  simp only [ticks, sum_range_succ]

theorem ticks_mono : Monotone (ticks g) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [ticks_succ]
  exact Nat.le_add_right _ _

theorem tape_write (t j : ℕ) :
    tape g (t+1) j = if j = ticks g t then g t else tape g t j := by
  rw [tape]

theorem tape_prefix {t T : ℕ} (h : t ≤ T) (j : ℕ) (hj : j < ticks g t) :
    tape g T j = tape g t j := by
  induction T, h using Nat.le_induction with
  | base => rfl
  | succ T h ih =>
    have hx := lt_of_lt_of_le hj (ticks_mono g h)
    rw [tape_write, if_neg hx.ne, ih]

theorem tape_read (T t : ℕ) (ht : t < T) (hg : g t ≠ 0) :
    tape g T (ticks g t) = g t := by
  have hx : ticks g t < ticks g (t+1) := by simp [ticks_succ,hg]
  rw [tape_prefix g (Nat.succ_le_of_lt ht) _ hx,tape_write, if_pos rfl]

theorem tape_bound (L : ℝ) (T : ℕ) (h : ∀ t < T, |g t| ≤ L) :
    ∀ j < ticks g T, |tape g T j| ≤ L := by
  induction T with
  | zero => simp [ticks]
  | succ T ih =>
    intro j hj
    rw [tape_write]
    split
    · exact h T (by omega)
    next hne =>
      rw [ticks_succ] at hj
      apply ih (fun i hi => h i (by omega)) j
      split at hj <;> omega

/-- Reindex any cost vanishing at zero feedback by the number of earlier nonzero rounds. -/
theorem tape_sum (F : ℕ → ℝ → ℝ) (hf : ∀ j, F j 0 = 0) (T : ℕ) :
    (∑ j ∈ range (ticks g T), F j (tape g T j)) =
      ∑ t ∈ range T, F (ticks g t) (g t) := by
  induction T with
  | zero => simp [ticks]
  | succ T ih =>
    have he : (∑ j ∈ range (ticks g T), F j (tape g (T+1) j)) =
        ∑ j ∈ range (ticks g T), F j (tape g T j) := by
      apply sum_congr rfl
      intro j hj
      rw [tape_write, if_neg (mem_range.mp hj).ne]
    rw [sum_range_succ (fun t => F (ticks g t) (g t)), ← ih, ticks_succ]
    by_cases h : g T = 0
    · rw [if_pos h, add_zero, h, hf, add_zero, he]
    · rw [if_neg h, sum_range_succ, he, tape_write, if_pos rfl]
end

section
variable (ε L : ℝ) (g : ℕ → ℝ)

theorem skip_past (T : ℕ) (g' : ℕ → ℝ) (h : ∀ i < T, g i = g' i) :
    skipPlay ε L g T = skipPlay ε L g' T := by
  have ht (t : ℕ) (ht : t ≤ T) : ticks g t = ticks g' t := by
    apply sum_congr rfl
    intro i hi
    rw [h i (lt_of_lt_of_le (mem_range.mp hi) ht)]
  have he (t : ℕ) (ht' : t ≤ T) : tape g t = tape g' t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [tape,tape,ht t (by omega),ih (by omega),h t ht']
  rw [skipPlay,skipPlay, ht T le_rfl, he T le_rfl]

/-- A longer tape gives exactly the same prediction at the original index. -/
theorem skip_sync (T t : ℕ) (ht : t ≤ T) :
    skipPlay ε L g t = ktPredict ε L (tape g T) (ticks g t) :=
  ktPredict_past ε L _ _ _ (fun j hj => (tape_prefix g ht j hj).symm)

theorem skip_pay (T : ℕ) :
    (∑ j ∈ range (ticks g T), tape g T j / L * ktPredict ε L (tape g T) j) =
      ∑ t ∈ range T, g t / L * skipPlay ε L g t := by
  refine (tape_sum g (fun j v => v / L * ktPredict ε L (tape g T) j)
    (by simp) T).trans ?_
  apply sum_congr rfl
  intro t ht
  rw [skip_sync ε L g T t (mem_range.mp ht).le]

theorem skip_wealth (T : ℕ) :
    ktWealth ε (fun j => -tape g T j / L) (ticks g T) =
      ε - ∑ t ∈ range T, g t / L * skipPlay ε L g t := by
  rw [ktWealth_linear, skip_pay]

/-- Section 13.8 counts only earlier nonzero gradients in the denominator. -/
theorem skip_update (T : ℕ) :
    skipPlay ε L g T =
      -(∑ t ∈ range T, g t) / (((ticks g T : ℝ) + 1) * L) *
        (ε - ∑ t ∈ range T, g t / L * skipPlay ε L g t) := by
  have he : (∑ j ∈ range (ticks g T), tape g T j) = ∑ t ∈ range T, g t :=
    tape_sum g (fun _ v => v) (fun _ => rfl) T
  rw [skipPlay,ktPredict_update, he, skip_pay]

theorem skip_regret_eq (T : ℕ) (u : ℝ) :
    (∑ t ∈ range T, g t * (skipPlay ε L g t - u)) =
      ∑ j ∈ range (ticks g T), tape g T j * (ktPredict ε L (tape g T) j - u) := by
  symm
  refine (tape_sum g (fun j v => v * (ktPredict ε L (tape g T) j - u))
    (by simp) T).trans ?_
  apply sum_congr rfl
  intro t ht
  rw [skip_sync ε L g T t (mem_range.mp ht).le]
end

section
variable (ε L : ℝ) (g : ℕ → ℝ) (T : ℕ)

theorem skip_empty (u : ℝ) (h : ticks g T = 0) :
    (∑ t ∈ range T, g t * (skipPlay ε L g t - u)) = 0 := by
  rw [skip_regret_eq,h]
  simp

/-- The scalar KT guarantee in nonzero time, including empty feedback histories. -/
theorem skip_regret (hε : 0 < ε) (hL : 0 < L) (hb : ∀ t < T, |g t| ≤ L) (u : ℝ) :
    (∑ t ∈ range T, g t * (skipPlay ε L g t - u)) ≤
      |u| * L * Real.sqrt (2 * (ticks g T : ℝ) *
        Real.log (1 + Real.exp 1 * |u| * (ticks g T : ℝ) / ε)) + ε * L := by
  by_cases hz : ticks g T = 0
  · rw [skip_empty ε L g T u hz]
    positivity
  rw [skip_regret_eq]
  let f := fun (t : ℕ) (x : ℝ) => tape g T t * x
  have hg (t : ℕ) (_ : t < ticks g T) : tape g T t ∈ SourceSubdifferential
      (fun x => (f t x : EReal)) (ktPredict ε L (tape g T) t) := by
    intro y
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    change tape g T t * ktPredict ε L (tape g T) t +
      (y - ktPredict ε L (tape g T) t) * tape g T t ≤ tape g T t * y
    exact le_of_eq (by ring)
  have hs := ktPredict_regret ε L hε hL f (tape g T) (ticks g T) (by omega) hg
    (tape_bound g L T hb) u
  simp only [mul_sub, sum_sub_distrib]
  exact hs
end

section
/-- The printed radicand of Problem 13.4 can be negative with positive initial capital. -/
theorem unit_domain :
    ∃ (ε u : ℝ) (g : ℕ → ℝ) (T : ℕ), 0 < ε ∧ (∀ t < T, |g t| ≤ 1) ∧
      (ticks g T : ℝ) * Real.log ((1 + |u| * (ticks g T : ℝ)) / ε) < 0 := by
  refine ⟨3,1,fun _ => 1,1,by norm_num,by simp,?_⟩
  have he : ticks (fun _ => 1) 1 = 1 := by norm_num [ticks]
  rw [he, Nat.cast_one, one_mul]
  exact Real.log_neg (by norm_num) (by norm_num)

theorem unit_small (ε : ℝ) (g : ℕ → ℝ) (T : ℕ) (hε : 0 < ε)
    (hb : ∀ t < T, |g t| ≤ 1) (u : ℝ) :
    (∑ t ∈ range T, g t * (skipPlay ε 1 g t - u)) ≤ ε + |u| * (ticks g T : ℝ) := by
  have h0 := skip_regret ε 1 g T hε zero_lt_one hb 0
  simp only [abs_zero,zero_mul,zero_add,mul_one] at h0
  rw [skip_regret_eq] at h0 ⊢
  simp only [sub_zero] at h0
  have hu : (∑ j ∈ range (ticks g T), -(tape g T j * u)) ≤ |u| * (ticks g T : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range (ticks g T), |u| := by
        apply sum_le_sum
        intro j hj
        refine le_trans (neg_le_abs _) ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg u) (tape_bound g 1 T hb j (mem_range.mp hj))
      _ = _ := by simp [mul_comm]
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_neg_distrib] at hu
  linarith

theorem unit_log (x y : ℝ) (hx : 2 ≤ x) (hy : x ≤ y) :
    Real.log (1 + Real.exp 1 * x) ≤ 4 * Real.log y := by
  have hx2 : 4 ≤ x^2 := by nlinarith
  have hxp : 0 < x := by linarith
  have he : 1 + Real.exp 1 * x ≤ x^4 := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_right h3 hxp.le, sq_nonneg (x^2-2)]
  have hh := Real.log_le_log (by positivity) (he.trans (pow_le_pow_left₀ hxp.le hy 4))
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh
end

section
/-- The rate of Problem 13.4 with a uniform constant on its real domain. -/
theorem unit_bound (ε : ℝ) (g : ℕ → ℝ) (T : ℕ) (hε : 0 < ε)
    (hb : ∀ t < T, |g t| ≤ 1) (u : ℝ) (hd : ticks g T = 0 ∨ ε ≤ 1 + |u| * (ticks g T : ℝ)) :
    0 ≤ (ticks g T : ℝ) * Real.log ((1 + |u| * (ticks g T : ℝ)) / ε) ∧
    (∑ t ∈ range T, g t * (skipPlay ε 1 g t - u)) ≤
      3 * (|u| * Real.sqrt ((ticks g T : ℝ) *
        Real.log ((1 + |u| * (ticks g T : ℝ)) / ε)) + ε) := by
  rcases hd with he|he
  · rw [skip_empty ε 1 g T u he, he, Nat.cast_zero, zero_mul]
    exact ⟨le_rfl, by positivity⟩
  let n := (ticks g T : ℝ)
  let x := |u| * n / ε
  let y := (1 + |u| * n) / ε
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hy : 1 ≤ y := (one_le_div hε).mpr he
  have hp : 0 ≤ n * Real.log y := mul_nonneg hn (Real.log_nonneg hy)
  refine ⟨hp,?_⟩
  by_cases hx : x ≤ 2
  · have hsmall : |u| * n ≤ 2 * ε := (div_le_iff₀ hε).mp hx
    apply le_trans (unit_small ε g T hε hb u)
    change ε + |u| * n ≤ 3 * (|u| * Real.sqrt (n * Real.log y) + ε)
    linarith [mul_nonneg (abs_nonneg u) (Real.sqrt_nonneg (n * Real.log y))]
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hε.le
  have hl := unit_log x y (not_le.mp hx).le hxy
  have hroot : Real.sqrt (2*n*Real.log (1 + Real.exp 1 * x)) ≤
      3 * Real.sqrt (n*Real.log y) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hp]
    nlinarith [mul_le_mul_of_nonneg_left hl hn]
  have h := skip_regret ε 1 g T hε zero_lt_one hb u
  simp only [mul_one] at h
  have heq : Real.exp 1 * |u| * (ticks g T : ℝ) / ε = Real.exp 1 * x := by
    dsimp [x,n]
    ring
  rw [heq] at h
  apply le_trans h
  change |u| * Real.sqrt (2*n*Real.log (1 + Real.exp 1 * x)) + ε ≤
    3 * (|u| * Real.sqrt (n * Real.log y) + ε)
  linarith [mul_le_mul_of_nonneg_left hroot (abs_nonneg u)]
end

end BanditRL.OnlineKT
