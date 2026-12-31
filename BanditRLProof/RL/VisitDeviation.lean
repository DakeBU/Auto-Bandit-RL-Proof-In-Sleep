import BanditRLProof.RL.VisitPrefix

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-77.
Control all state and action rows at a fixed stage and sample size by a union over signs.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def visitRadius (S : ℕ) (L : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt (S * L / n)

theorem visit_log_split {S A : ℕ} (H K : ℕ) (δ : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    Real.log (2 * ((S:ℝ) * A * H * K) / (δ/2)) ≤ 2 * tabularLog S A H K δ := by
  have hl := (tabular_log_range S A H K δ hS hA hH hK hd hu).1
  have hs : 0 < 2 * (S:ℝ) * A * H * K / δ := by positivity
  rw [show 2 * ((S:ℝ) * A * H * K) / (δ/2) = 2 * (2 * S * A * H * K / δ) by ring,
    Real.log_mul (by norm_num) hs.ne']
  unfold tabularLog at *
  linarith

theorem prefix_sign_budget {S A : ℕ} (H K : ℕ) (δ : ℝ) (n : ℕ) (hn : 0 < n)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    (S:ℝ) * A * 2^S * Real.exp (-(n:ℝ) * (visitRadius S (tabularLog S A H K δ) n)^2 / 2) ≤
      (δ/2) / ((H:ℝ)*K) := by
  let D := visitRadius S (tabularLog S A H K δ) n
  have hl : 0 ≤ tabularLog S A H K δ :=
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans
      (tabular_log_range S A H K δ hS hA hH hK hd hu).1
  have hm : 1 ≤ (S:ℝ)*A*H*K := by
    exact_mod_cast (show 1 ≤ S*A*H*K from Nat.succ_le_of_lt (by positivity))
  have he : (n:ℝ) * D^2 = 4 * S * tabularLog S A H K δ := by
    dsimp [D,visitRadius]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h := DiscountedRL.sign_budget (n := (n:ℝ)) (D := D) hS hm
    (show 0 < δ/2 by positivity) (by linarith) (by
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left
        (visit_log_split H K δ hS hA hH hK hd hu) (show 0 ≤ (S:ℝ) by positivity)])
  rw [le_div_iff₀ (by positivity)]
  convert h using 1
  unfold D
  ring

theorem fixed_row_event {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p)
    (h n : ℕ) (hh : h < H) (hn : 0 < n) (hu' : n ≤ K) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (δ/2) / ((H:ℝ)*K) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (fun i => X h p i ω) n z|) ≤
          visitRadius S (tabularLog S A H K δ) n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let Y := fun p (i : Fin n) => X h p i.val
  obtain ⟨E,hE,hb,he⟩ := DiscountedRL.rows_event μ (M.P h) Y
    (fun p i => hm h hh p i.val (i.isLt.trans_le hu'))
    (fun p => hi h hh p n hn hu') (fun p i => hp h hh p i.val (i.isLt.trans_le hu'))
    (show 0 ≤ visitRadius S (tabularLog S A H K δ) n by unfold visitRadius; positivity)
  refine ⟨E,hE,?_,?_⟩
  · simp only [Fintype.card_fin] at hb
    exact (sub_le_sub_left (prefix_sign_budget H K δ n hn hS hA hH hK hd hu) 1).trans hb
  · intro ω hw p
    simp_rw [stream_fraction]
    exact he ω hw p

end BanditRLProof.RL.TabularExploration
