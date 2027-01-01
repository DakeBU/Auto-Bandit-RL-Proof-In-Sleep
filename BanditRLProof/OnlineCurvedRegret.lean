import BanditRLProof.OnlineCurvedStep

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8 and Remark 4.9, pp. 19–20, 34–35 and 37–38.
Theorem 4.7. Use the shared projected history policy with arbitrary legal feedback. Sum the per-round inequalities and retain the helpful terminal distance before dropping it.
-/

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem terminal_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ : ℕ → ℝ)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hl : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t))
    (hm : ∀ t < T, 0 < μ t) (hc : ∀ t < T, curvature (loss t) V.carrier (μ t))
    (hg : LegalFeedback V (curvedStep μ) loss x₁ p T) (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep μ) loss x₁ p u T +
      (∑ i ∈ range T, μ i) * ‖output V (curvedStep μ) loss x₁ p T - u‖^2 / 2 ≤
      (∑ t ∈ range T, ‖selected V (curvedStep μ) loss x₁ p t‖^2 / (∑ i ∈ range (t+1), μ i)) / 2 := by
  unfold regret
  induction T with
  | zero => simp
  | succ t ih =>
    have cut (i : ℕ) (hi : i < t) : i < t+1 := Nat.lt_succ_of_lt hi
    have hi := ih (fun i h => hl i (cut i h)) (fun i h => hm i (cut i h))
      (fun i h => hc i (cut i h)) (fun i h => hg i (cut i h))
    have ht := Nat.lt_succ_self t
    have hb : 0 ≤ ∑ i ∈ range t, μ i :=
      sum_nonneg fun i hi => (hm i (cut i (mem_range.mp hi))).le
    have hs := potential_step V (loss t) (hl t ht) (μ t) (hm t ht) (hc t ht)
      _ hb _ (output_mem V (curvedStep μ) loss x₁ p hx t) _ (hg t ht) u hu
    rw [sum_range_succ, sum_range_succ (n := t) μ, sum_range_succ (n := t) (f := fun i =>
      ‖selected V (curvedStep μ) loss x₁ p i‖^2 / (∑ j ∈ range (i+1), μ j)),
      output_succ,show curvedStep μ t = _ from congrArg Inv.inv (sum_range_succ μ t),
      sum_range_succ (n := t) μ]
    linarith only [hs,hi]

theorem theorem_4_7 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ : ℕ → ℝ)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hl : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t))
    (hm : ∀ t < T, 0 < μ t) (hc : ∀ t < T, curvature (loss t) V.carrier (μ t))
    (hg : LegalFeedback V (curvedStep μ) loss x₁ p T) (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep μ) loss x₁ p u T ≤
      (∑ t ∈ range T, ‖selected V (curvedStep μ) loss x₁ p t‖^2 / (∑ i ∈ range (t+1), μ i)) / 2 := by
  have h := terminal_regret V μ loss x₁ p T hx hl hm hc hg u hu
  have hb : 0 ≤ ∑ i ∈ range T, μ i :=
    sum_nonneg fun i hi => (hm i (mem_range.mp hi)).le
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

end BanditRL.OnlineSubgradientPolicy
