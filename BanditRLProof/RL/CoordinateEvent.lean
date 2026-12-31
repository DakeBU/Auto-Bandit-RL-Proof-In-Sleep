import BanditRLProof.RL.HitDeviation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80-81.
Cover all successor coordinates, positive sample sizes and unseen rows on one event.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def refinedLog (S A H K : ℕ) (δ : ℝ) : ℝ :=
  Real.log (2 * (S:ℝ)^2 * A * H * K / δ)

theorem refined_budget (S A H K : ℕ) (δ : ℝ) (hS : 0 < S) (hA : 0 < A) (hH : 0 < H)
    (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    let d := δ / ((S:ℝ)^2 * A * H * K)
    0 < d ∧ d < 1 ∧ Real.log (2/d) = refinedLog S A H K δ ∧ Real.log 2 ≤ refinedLog S A H K δ := by
  intro d
  have s : (1:ℝ) ≤ S := by exact_mod_cast hS
  have a : (1:ℝ) ≤ A := by exact_mod_cast hA
  have h : (1:ℝ) ≤ H := by exact_mod_cast hH
  have k : (1:ℝ) ≤ K := by exact_mod_cast hK
  have bc : 1 ≤ (S:ℝ)^2 * A * H * K := by
    calc
      (1:ℝ) = 1^2 * 1 * 1 * 1 := by norm_num
      _ ≤ (S:ℝ)^2 * A * H * K := by gcongr
  have r := tabular_log_range S A H K δ hS hA hH hK hd hu
  refine ⟨by unfold d; positivity,?_,?_,r.1.trans r.2⟩
  · exact (div_lt_one (by positivity)).2 (hu.trans_le bc)
  · unfold d refinedLog
    congr 1
    rw [div_div_eq_mul_div]
    ring

theorem all_coordinates {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < H, ∀ p, ∀ n, 0 < n → n ≤ K → ∀ z,
        |streamWeight (fun i => X h p i ω) n z - (M.P h p).real {z}| ≤
          coordinateRadius ((M.P h p).real {z}) (refinedLog S A H K δ) n := by
  let I := Fin H × (Fin S × Fin A) × Fin K × Fin S
  let d := δ / ((S:ℝ)^2 * A * H * K)
  let P := fun (i : I) (ω : Ω) =>
    |streamWeight (fun j => X i.1.val i.2.1 j ω) (i.2.2.1.val+1) i.2.2.2 -
      (M.P i.1.val i.2.1).real {i.2.2.2}| ≤ coordinateRadius
      ((M.P i.1.val i.2.1).real {i.2.2.2}) (refinedLog S A H K δ) (i.2.2.1.val+1)
  obtain ⟨dp,du,eq,_⟩ := refined_budget S A H K δ hS hA hH hK hd hu
  have each (i : I) : ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧ ∀ ω ∈ E, P i ω := by
    have hl : i.2.2.1.val + 1 ≤ K := i.2.2.1.isLt
    have B := coordinate_prefix μ (M.P i.1 i.2.1) (X i.1 i.2.1)
      (Nat.succ_pos i.2.2.1.val)
      (fun j hj => hm _ i.1.isLt _ j (hj.trans_le hl))
      (hi _ i.1.isLt _ _ (Nat.succ_pos _) hl)
      (fun j hj => hp _ i.1.isLt _ j (hj.trans_le hl)) i.2.2.2 d dp du
    change Real.log (2/d) = _ at eq
    rw [eq] at B
    exact B
  obtain ⟨E,hE,hb,he⟩ := simultaneous_events μ d P each
  have hc : (Fintype.card I:ℝ) * d = δ := by
    simp only [d,I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    field_simp
  rw [hc] at hb
  refine ⟨E,hE,hb,?_⟩
  intro ω hw h hh p n hn hnk z
  cases n with
  | zero => omega
  | succ n => exact he ω hw (⟨h,hh⟩,p,⟨n,hnk⟩,z)

theorem empty_coordinate {S : ℕ} (ν : Measure (Fin S)) [IsProbabilityMeasure ν]
    (q : Fin S → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1) (L : ℝ)
    (hl : Real.log 2 ≤ L) (z : Fin S) :
    |q z - ν.real {z}| ≤ coordinateRadius (ν.real {z}) L 0 := by
  have h1 : q z ≤ 1 :=
    (single_le_sum (f := q) (fun z _ => hq z) (mem_univ z)).trans_eq ht
  have pp : ν.real {z} ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := ν) (Set.subset_univ ({z} : Set (Fin S))))
  have pm : 0 ≤ ν.real {z} := measureReal_nonneg
  have bd : |q z - ν.real {z}| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hq z]
  refine bd.trans ?_
  simp only [coordinateRadius,Nat.cast_zero,zero_add,div_one]
  linarith only [hl,Real.log_two_gt_d9,Real.sqrt_nonneg (ν.real {z} * L)]

theorem lemma_6_8 {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
      ∀ h < H, ∀ k < K, ∀ p, ∀ q : Fin S → ℝ, (∀ z, 0 ≤ q z) → ∑ z, q z = 1 →
      ∀ z, |stageModel x a h k p q z - (M.P h p).real {z}| ≤
        coordinateRadius ((M.P h p).real {z}) (refinedLog S A H K δ) (stageVisits x a h k p) := by
  obtain ⟨E,hE,hb,he⟩ := all_coordinates H K δ M μ X hS hA hH hK hd hu hm hi hp
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hr h hh k hk p q hq ht z
  by_cases hn : stageVisits x a h k p = 0
  · rw [hn,(stage_unvisited x a h k p q hn).1]
    exact empty_coordinate (M.P h p) q hq ht _
      (refined_budget S A H K δ hS hA hH hK hd hu).2.2.2 z
  · have pos := Nat.pos_of_ne_zero hn
    rw [prefix_rows H K (fun j u i => X j u i ω) x a hr h k hh hk p pos q z]
    exact he ω hw h hh p _ pos ((stage_visits_le x a h k p).trans hk.le) z

end BanditRLProof.RL.TabularExploration
