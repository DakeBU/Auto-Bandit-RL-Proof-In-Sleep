import BanditRLProof.RL.AscentStep

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, p. 116.
Lemma 9.8. The sum involves gradients at indices below T, and the final objective is evaluated at T. A finite upper bound suffices for the supremum comparison.
-/

open Finset
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem ascent_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    (θ : ℕ → E) (T : ℕ) (hu : ∀ t < T, θ (t+1) = θ t + (1/β) • gradient J (θ t)) :
    1/(2*β) * (∑ t ∈ range T, ‖gradient J (θ t)‖^2) ≤ J (θ T) - J (θ 0) := by
  rw [Finset.mul_sum, ← sum_range_sub (fun t => J (θ t)) T]
  refine sum_le_sum ?_
  intro t ht
  rw [hu t (mem_range.mp ht)]
  linarith only [reciprocal_gain hb hs (θ t)]

theorem least_le_mean (v : ℕ → ℝ) {T : ℕ} (ht : 0 < T) :
    (range T).inf' (nonempty_range_iff.mpr ht.ne') v ≤ (∑ t ∈ range T, v t) / T := by
  apply (le_div_iff₀ (show (0 : ℝ) < T by exact_mod_cast ht)).mpr
  rw [mul_comm]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (f := fun _ => (range T).inf' (nonempty_range_iff.mpr ht.ne') v)
      (g := v) (fun t (h : t ∈ range T) => inf'_le v h))

theorem lemma_9_8 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    (θ : ℕ → E) (T : ℕ) (hu : ∀ t < T, θ (t+1) = θ t + (1/β) • gradient J (θ t))
    (hJ : BddAbove (Set.range J)) (ht : 0 < T) :
    (range T).inf' (nonempty_range_iff.mpr ht.ne') (fun t => ‖gradient J (θ t)‖ ^ 2) ≤
      2*β*(sSup (Set.range J) - J (θ 0)) / T := by
  refine (least_le_mean _ ht).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have b := (ascent_budget hb hs θ T hu).trans
    (sub_le_sub_right (le_csSup hJ (Set.mem_range_self (f := J) (θ T))) _)
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 2*β)] at b
  exact b

end BanditRLProof.PolicyGradient
