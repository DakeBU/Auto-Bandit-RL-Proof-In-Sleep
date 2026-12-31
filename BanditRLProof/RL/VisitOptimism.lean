import BanditRLProof.RL.ModelAccuracy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-79.
Control optimism and the error against the data-dependent plan, including unvisited rows.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem probability_span {S : ℕ} (ν : Measure (Fin S)) [IsProbabilityMeasure ν]
    (q v : Fin S → ℝ) (H : ℕ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (hv : ∀ z, v z ∈ Set.Icc 0 (H:ℝ)) :
    |(∑ z, q z * v z) - ∫ z, v z ∂ν| ≤ H := by
  have h1 : 0 ≤ ∑ z, q z * v z := sum_nonneg fun z _ => mul_nonneg (hq z) (hv z).1
  have h2 : (∑ z, q z * v z) ≤ H := calc
    _ ≤ ∑ z, q z * (H:ℝ) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hv z).2 (hq z)
    _ = _ := by rw [← sum_mul,ht,one_mul]
  have h3 : 0 ≤ ∫ z, v z ∂ν := integral_nonneg fun z => (hv z).1
  have h4 : (∫ z, v z ∂ν) ≤ H := by
    refine (integral_mono Integrable.of_finite (integrable_const (H:ℝ))
      (fun z => (hv z).2)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem adaptive_estimate {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (ha : modelAccuracy H K δ M x a)
    (hH : 0 < H) (hd : 0 < δ) (hu : δ < 1) (h k : ℕ) (hh : h < H) (hk : k < K)
    (p : Fin S × Fin A) (q v : Fin S → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (hv : ∀ z, v z ∈ Set.Icc 0 (H:ℝ)) :
    |(∑ z, stageModel x a h k p q z * v z) - ∫ z, v z ∂M.P h p| ≤
      2 * Real.sqrt 2 * H * Real.sqrt (S * tabularLog S A H K δ / ((stageVisits x a h k p:ℝ)+1)) := by
  let n := stageVisits x a h k p
  let L := tabularLog S A H K δ
  have hs : 0 < S := Nat.zero_lt_of_lt (x 0 0).isLt
  have hl : Real.log 2 ≤ L := (tabular_log_range S A H K δ hs
    (Nat.zero_lt_of_lt (a 0 0).isLt) hH (Nat.zero_lt_of_lt hk) hd hu).1
  have hL : 0 ≤ L := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hl
  have hb : 2 * Real.sqrt 2 * H * Real.sqrt (S * L / ((n:ℝ)+1)) =
      (H:ℝ) * (2 * Real.sqrt (2 * (S * L / ((n:ℝ)+1)))) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hb]
  by_cases hn : 0 < n
  · have he := (ha h hh k hk p hn q).1
    refine (row_integral_error (M.P h p) _ v H _ (by positivity)
      (fun z => by rw [abs_of_nonneg (hv z).1]; exact (hv z).2) he).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    change (S:ℝ) * L / n ≤ _
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (S:ℝ)*L by positivity)]
  · have he := stage_stochastic x a h k p q hq ht
    refine (probability_span (M.P h p) _ v H he.1 he.2 hv).trans ?_
    rw [show n = 0 by omega,Nat.cast_zero,zero_add,div_one]
    have hs' : (1:ℝ) ≤ S := by exact_mod_cast hs
    have hx : (1:ℝ) ≤ 2 * (S * L) := by
      linarith only [Real.log_two_gt_d9,hl,mul_le_mul_of_nonneg_right hs' hL]
    have hy := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_one] at hy
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hy])

theorem planned_range {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1) (h : ℕ) (z : Fin S) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    calendarValue M H b P h z ∈ Set.Icc 0 (H:ℝ) := by
  intro L N P b
  have ht' (i : ℕ) (hi : i < H-h) : i < H := hi.trans_le (Nat.sub_le _ _)
  have hp (i : ℕ) (hi : i < H-h) (p : Fin S × Fin A) : ∀ z, 0 ≤ P i p z :=
    (stage_stochastic x a (H-(i+1)) k p (q i p) (hq i (ht' i hi) p) (ht i (ht' i hi) p)).1
  have hb := tabular_value_range (reverseData M H).r b P (H-h)
    (fun i _ p => ((reverseData M H).bounds i p).1)
    (fun i _ p => (tabular_bonus_range H (H-(i+1)) L (N i p) (Nat.sub_le _ _)).1) hp z
  exact ⟨hb.1,hb.2.trans (Nat.cast_le.mpr (Nat.sub_le _ _))⟩

theorem optimism_and_prediction {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
        modelAccuracy H K δ M x a ∧
        ∀ k < K, ∀ q : ℕ → Fin S × Fin A → Fin S → ℝ,
        (∀ i < H, ∀ p z, 0 ≤ q i p z) → (∀ i < H, ∀ p, ∑ z, q i p z = 1) →
        let L := tabularLog S A H K δ
        let N := fun i p => stageVisits x a (H-(i+1)) k p
        let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
        let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
        (∀ h ≤ H, ∀ s, envelope (atStage M H h) s ≤ calendarValue M H b P h s) ∧
        ∀ h < H, ∀ p,
          |(∑ z, P (H-(h+1)) p z * calendarValue M H b P (h+1) z) -
            ∫ z, calendarValue M H b P (h+1) z ∂M.P h p| ≤
            2 * Real.sqrt 2 * H * Real.sqrt (S * L / ((stageVisits x a h k p:ℝ)+1)) := by
  obtain ⟨E,hE,hb,he⟩ := model_event H K δ M μ X hS hH hK hd hu hm hi hp
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hr
  have ha := he ω hw x a hr
  refine ⟨ha,?_⟩
  intro k hk q hq ht L N P b
  refine ⟨calendar_optimism H K δ M x a ha k hk hH hd hu q hq ht,?_⟩
  intro h hh p
  have hj : H-(h+1) < H := by omega
  have hr' : P (H-(h+1)) p = stageModel x a h k p (q (H-(h+1)) p) := by
    unfold P
    rw [show H-(H-(h+1)+1) = h by omega]
  rw [hr']
  exact adaptive_estimate H K δ M x a ha hH hd hu h k hh hk p _
    (calendarValue M H b P (h+1)) (hq _ hj p) (ht _ hj p)
    (planned_range H K δ M x a k q hq ht (h+1))

end BanditRLProof.RL.TabularExploration
