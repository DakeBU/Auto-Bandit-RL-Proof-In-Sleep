import BanditRLProof.OnlineKTWitnessInterval

/-!
A root estimate is used only after checking its two squared endpoints.
The logarithmic threshold is bounded separately over the reals.
-/

namespace BanditRL.OnlineKT.ScalarWitness

def rootBox (k : ℤ) : Box := ⟨k,k+1⟩

def validRoot (a b : ℕ) (k : ℤ) : Bool :=
  decide (0 ≤ k ∧ k*k*b ≤ Q*Q*a ∧ Q*Q*a ≤ (k+1)*(k+1)*b)

theorem root_has {a b : ℕ} {k : ℤ} (hb : 0 < b) (h : validRoot a b k) :
    (rootBox k).Has (Real.sqrt ((a:ℝ) / b)) := by
  unfold validRoot at h
  obtain ⟨hk,hl,hr⟩ := of_decide_eq_true h
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (k:ℝ)*k*b ≤ Q*Q*a := by exact_mod_cast hl
  have hr' : (Q:ℝ)*Q*a ≤ (k+1)*(k+1)*b := by exact_mod_cast hr
  have hp : (0:ℝ) < b := by positivity
  have hq := Qpos
  have id : (Q:ℝ)*Real.sqrt ((a:ℝ)/b) = Real.sqrt ((Q:ℝ)*Q*a/b) := by
    rw [mul_div_assoc,Real.sqrt_mul (by positivity),Real.sqrt_mul_self hq.le]
  unfold Box.Has rootBox
  simp only [Int.cast_add,Int.cast_one,id]
  constructor
  · rw [Real.le_sqrt hk' (by positivity),le_div_iff₀ hp,pow_two]
    exact hl'
  · rw [Real.sqrt_le_iff,div_le_iff₀ hp,pow_two]
    exact ⟨by positivity,hr'⟩

def gradBox (t : ℕ) (k : ℤ) : Box :=
  if 354 < t then Box.point (-1) else
  if t ≤ 2 ∨ t % 2 = 0 then Box.point 1 else (rootBox k).neg

theorem grad_has {t : ℕ} {k : ℤ} (h : validRoot t (t+1) k) :
    (gradBox t k).Has (g t) := by
  unfold gradBox g
  split
  · simpa using Box.has_point (-1)
  split
  · simpa using Box.has_point 1
  · simpa using (root_has (Nat.succ_pos t) h).neg

theorem eta_has {t : ℕ} {k : ℤ} (ht : 0 < t) (h : validRoot 1 (2*t) k) :
    (rootBox k).Has (Real.sqrt 2 / (2 * Real.sqrt t)) := by
  have id : Real.sqrt ((1:ℝ) / (↑(2*t:ℕ):ℝ)) = Real.sqrt 2 / (2 * Real.sqrt t) := by
    push_cast
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt t) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  rw [← id]
  simpa using root_has (by omega : 0 < 2*t) h

theorem gradients (t : ℕ) : |g t| ≤ 1 := by
  unfold g
  split
  · norm_num
  split
  · norm_num
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
    exact ⟨by norm_num, by rw [div_le_iff₀ (by positivity)]; linarith⟩

theorem printed_upper :
    100 * (Real.sqrt (Real.log (Real.exp 1 * 100 * 512 + 1)) + 1) * Real.sqrt (2 * 512) + 1 <
      14401 := by
  have hl : Real.log (Real.exp 1 * 100 * 512 + 1) < 12 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    calc
      _ < (271/100 : ℝ)^12 := by linarith [Real.exp_one_lt_three]
      _ ≤ Real.exp 1 ^ 12 := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hu := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 7/2)).mpr
    (hl.trans (by norm_num : (12:ℝ) < (7/2)^2))
  rw [show Real.sqrt (2 * 512) = 32 by
    rw [show (2 * 512 : ℝ) = 32^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  linarith

end BanditRL.OnlineKT.ScalarWitness
