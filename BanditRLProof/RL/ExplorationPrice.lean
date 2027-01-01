import BanditRLProof.RL.EpisodeRegret

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-80.
Bound the exploration bonus and signed prediction error by one price for each visit.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def visitCoefficient (S H : ℕ) (L : ℝ) : ℝ :=
  (2 + 2 * Real.sqrt 2) * H * Real.sqrt (S * L)

theorem bonus_state_bound (S H h n : ℕ) (L : ℝ) (hS : 0 < S) (hl : 0 ≤ L) :
    tabularBonus H h L n ≤ 2 * H * Real.sqrt (S * L / ((n:ℝ)+1)) := by
  refine le_trans (min_le_right _ _) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have h : (1:ℝ) ≤ S := by exact_mod_cast hS
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hl h) (by positivity)

theorem bonus_with_error (S H h n : ℕ) (L e : ℝ) (hS : 0 < S) (hl : 0 ≤ L)
    (he : |e| ≤ 2 * Real.sqrt 2 * H * Real.sqrt (S * L / ((n:ℝ)+1))) :
    tabularBonus H h L n + e ≤ visitCoefficient S H L * (1 / Real.sqrt ((n:ℝ)+1)) := by
  have upper := add_le_add (bonus_state_bound S H h n L hS hl)
    (le_trans (le_abs_self e) he)
  refine le_trans upper (le_of_eq ?_)
  rw [Real.sqrt_div (by positivity)]
  unfold visitCoefficient
  ring

theorem planned_charge_bound {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (ha : modelAccuracy H K δ M x a)
    (k : ℕ) (hk : k < K) (hS : 0 < S) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (h : ℕ) (hh : h < H) (p : Fin S × Fin A) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    modelCharge M H b P h p ≤ visitCoefficient S H L *
      (1 / Real.sqrt ((stageVisits x a h k p:ℝ)+1)) := by
  intro L N P b
  have hl : 0 ≤ L := le_trans (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (tabular_log_range S A H K δ hS (NeZero.pos A) hH hK hd hu).1
  let i := H-(h+1)
  have hi : i < H := by unfold i; omega
  have hj : H-(i+1) = h := by unfold i; omega
  have he := adaptive_estimate H K δ M x a ha hH hd hu h k hh hk p (q i p)
    (calendarValue M H b P (h+1)) (hq i hi p) (ht i hi p)
    (planned_range H K δ M x a k q hq ht (h+1))
  have h1 : b i p = tabularBonus H h L (stageVisits x a h k p) := by
    change tabularBonus H (H-(i+1)) L (stageVisits x a (H-(i+1)) k p) = _
    rw [hj]
  have h2 : P i p = stageModel x a h k p (q i p) := by
    change stageModel x a (H-(i+1)) k p (q i p) = _
    rw [hj]
  unfold modelCharge
  change b i p + ((∑ z, P i p z * calendarValue M H b P (h+1) z) -
    ∫ z, calendarValue M H b P (h+1) z ∂M.P h p) ≤ _
  rw [h1,h2]
  exact bonus_with_error S H h _ L _ hS hl he

end BanditRLProof.RL.TabularExploration
