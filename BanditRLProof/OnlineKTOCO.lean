import BanditRLProof.OnlineKTWealth
import BanditRLProof.OnlineLearningRegret
import BanditRLProof.OnlineSubgradientBasic

/-!
# One-dimensional KT online convex optimization

Orabona, arXiv:1912.13213v10, Algorithm 13.2 (PDF p.225) and the unnumbered
bound on p.226. Round t+1 reads only g 0 through g (t-1). The feedback
stream supplies bounded global supports at the played points. The proof
uses a direct scalar exponential estimate instead of evaluating a conjugate.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineLearning
namespace BanditRL.OnlineKT
noncomputable section

def ktPredict (ε L : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  let c := fun i => -g i / L
  ktPrefix c t / ((t : ℝ) + 1) * ktWealth ε c t

theorem ktPredict_past (ε L : ℝ) (g g' : ℕ → ℝ) (t : ℕ)
    (h : ∀ i < t, g i = g' i) :
    ktPredict ε L g t = ktPredict ε L g' t := by
  let c := fun i => -g i / L
  let d := fun i => -g' i / L
  have hs (n : ℕ) (hn : n ≤ t) : ktPrefix c n = ktPrefix d n := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [c, d]
    rw [h i (lt_of_lt_of_le (mem_range.mp hi) hn)]
  have hw (n : ℕ) (hn : n ≤ t) : ktWealth ε c n = ktWealth ε d n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hcoin : c n = d n := by simp only [c, d, h n hn]
      rw [ktWealth, ktWealth, ih (by omega), hcoin, hs n (by omega)]
  change ktPrefix c t / _ * ktWealth ε c t = ktPrefix d t / _ * ktWealth ε d t
  rw [hs t le_rfl, hw t le_rfl]

theorem ktWealth_linear (ε L : ℝ) (g : ℕ → ℝ) (T : ℕ) :
    ktWealth ε (fun i => -g i / L) T =
      ε - ∑ t ∈ range T, g t / L * ktPredict ε L g t := by
  induction T with
  | zero => simp [ktWealth]
  | succ T ih =>
    rw [ktWealth, sum_range_succ, sub_add_eq_sub_sub, ← ih]
    unfold ktPredict
    ring

theorem ktPredict_update (ε L : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ktPredict ε L g t =
      -(∑ i ∈ range t, g i) / (((t : ℝ) + 1) * L) *
        (ε - ∑ i ∈ range t, g i / L * ktPredict ε L g i) := by
  unfold ktPredict
  dsimp only
  rw [ktWealth_linear, ktPrefix, ← Finset.sum_div, Finset.sum_neg_distrib]
  simp only [ktPredict, div_eq_mul_inv, mul_inv_rev]
  ring

-- For the distance z above the cutoff, exp(z²/2) covers the linear excess z.
private theorem excess_le_exp (z : ℝ) : z ≤ Real.exp (z^2/2) := by
  exact le_trans (by nlinarith [sq_nonneg (z-1)] : z ≤ z^2/2+1) (Real.add_one_le_exp _)

-- A pointwise envelope, including the zero comparator. No optimizer is needed.
private theorem scalar_envelope (n ε u x : ℝ) (hn : 0 < n) (hε : 0 < ε) :
    u * x ≤ |u| * Real.sqrt (2*n*Real.log (1 + Real.exp 1 * |u| * n / ε)) +
      ε * Real.exp (x^2/(2*n) - Real.log n / 2 - 1) := by
  let a := 1 + Real.exp 1 * |u| * n / ε
  let q := Real.sqrt (2*n*Real.log a)
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = 2*n*Real.log a :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg ha))
  refine le_trans ((le_abs_self (u*x)).trans_eq (abs_mul u x)) ?_
  change |u| * |x| ≤ |u| * q + _
  by_cases h : |x| ≤ q
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity)
  let z := (|x| - q) / Real.sqrt n
  have hs := Real.sqrt_pos.mpr hn
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hs.le
  have hz2 : z^2 = (|x| - q)^2 / n := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt hn.le]
  have hexp : Real.log a + z^2/2 ≤ x^2/(2*n) := by
    rw [hz2]
    field_simp
    nlinarith [sq_abs x, mul_nonneg hq (sub_nonneg.mpr (le_of_not_ge h))]
  have hprod : (Real.exp 1 * |u| * n / ε) * z ≤ Real.exp (x^2/(2*n)) := by
    calc
      _ ≤ a * Real.exp (z^2/2) :=
        mul_le_mul (by dsimp [a]; linarith) (excess_le_exp z) hz (by linarith)
      _ = Real.exp (Real.log a + z^2/2) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < a)]
      _ ≤ _ := Real.exp_le_exp.mpr hexp
  rw [Real.exp_sub, Real.exp_sub, Real.exp_half, Real.exp_log hn]
  apply sub_le_iff_le_add'.mp
  calc
    _ = ε * ((Real.exp 1 * |u| * n / ε * z) / Real.sqrt n / Real.exp 1) := by
      dsimp [z]
      field_simp
      rw [Real.sq_sqrt hn.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hprod hs.le)
        (Real.exp_pos _).le) hε.le

theorem ktPredict_regret (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (loss : ℕ → ℝ → ℝ) (g : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hg : ∀ t < T, g t ∈ SourceSubdifferential
      (fun x => (loss t x : EReal)) (ktPredict ε L g t))
    (hb : ∀ t < T, |g t| ≤ L) :
    ∀ u : ℝ, comparatorRegret loss (ktPredict ε L g) u T ≤
      |u| * L * Real.sqrt (2 * (T : ℝ) *
        Real.log (1 + Real.exp 1 * |u| * (T : ℝ) / ε)) + ε * L := by
  intro u
  let c := fun t => -g t / L
  have hc (t : ℕ) (ht : t < T) : |c t| ≤ 1 := by
    rw [show c t = -g t / L from rfl, abs_div, abs_neg, abs_of_pos hL]
    exact (div_le_one hL).mpr (hb t ht)
  obtain ⟨hW, hF⟩ := ktWealth_two_step ε hε c T hT hc
  have hn : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have he := (scalar_envelope T ε u (ktPrefix c T) hn hε).trans
    (add_le_add_right (hF.trans hW) _)
  unfold comparatorRegret
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range T, g t * (ktPredict ε L g t - u) := by
      apply Finset.sum_le_sum
      intro t ht
      have hs := hg t (mem_range.mp ht) u
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hs
      change loss t (ktPredict ε L g t) + (u - ktPredict ε L g t) * g t ≤ loss t u at hs
      linarith only [hs]
    _ = L * (ε - ktWealth ε c T + u * ktPrefix c T) := by
      dsimp [c]
      rw [ktWealth_linear, sub_sub_cancel, ktPrefix, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he hL.le]

end
end BanditRL.OnlineKT
