import BanditRLProof.RL.VisitDeviation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-77.
Combine all positive sample sizes and stages before substituting a random count.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem simultaneous_events {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : ℝ) (P : ι → Ω → Prop)
    (hp : ∀ i, ∃ E : Set Ω, MeasurableSet E ∧ 1 - b ≤ μ.real E ∧ ∀ ω ∈ E, P i ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Fintype.card ι * b ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ i, P i ω := by
  choose E hm he using hp
  let B := ⋃ i, (E i)ᶜ
  have hB : MeasurableSet B := MeasurableSet.iUnion fun i => (hm i).compl
  have hb : μ.real B ≤ Fintype.card ι * b := by
    refine (measureReal_iUnion_fintype_le (fun i => (E i)ᶜ)).trans ?_
    calc
      _ ≤ ∑ _ : ι, b := sum_le_sum fun i _ => by
        linarith only [probReal_add_probReal_compl (μ := μ) (hm i), (he i).1]
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  refine ⟨Bᶜ,hB.compl,by linarith only [probReal_add_probReal_compl (μ := μ) hB,hb],?_⟩
  intro ω hw i
  apply (he i).2
  by_contra hn
  exact hw (Set.mem_iUnion.mpr ⟨i,hn⟩)

theorem sample_size_event {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p)
    (h : ℕ) (hh : h < H) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (δ/2) / H ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ n, 0 < n → n ≤ K →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (fun i => X h p i ω) n z|) ≤
          visitRadius S (tabularLog S A H K δ) n := by
  let P := fun (j : Fin K) ω => ∀ p, (∑ z, |(M.P h p).real {z} -
    streamWeight (fun i => X h p i ω) (j.val+1) z|) ≤
      visitRadius S (tabularLog S A H K δ) (j.val+1)
  obtain ⟨E,hE,hb,he⟩ := simultaneous_events μ ((δ/2)/((H:ℝ)*K)) P
    (fun j => fixed_row_event H K δ M μ X hS hA hH hK hd hu hm hi hp h
      (j.val+1) hh (Nat.succ_pos _) j.isLt)
  refine ⟨E,hE,?_,?_⟩
  · rw [Fintype.card_fin,show (K:ℝ) * (δ/2/((H:ℝ)*K)) = δ/2/H by field_simp] at hb
    exact hb
  · intro ω hw n hn hle
    cases n with
    | zero => omega
    | succ n => exact he ω hw ⟨n,hle⟩

theorem prefix_event {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < H, ∀ n, 0 < n → n ≤ K →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (fun i => X h p i ω) n z|) ≤
          visitRadius S (tabularLog S A H K δ) n := by
  let P := fun (h : Fin H) ω => ∀ n, 0 < n → n ≤ K →
    ∀ p, (∑ z, |(M.P h.val p).real {z} - streamWeight (fun i => X h.val p i ω) n z|) ≤
      visitRadius S (tabularLog S A H K δ) n
  obtain ⟨E,hE,hb,he⟩ := simultaneous_events μ ((δ/2)/H) P
    (fun h => sample_size_event H K δ M μ X hS hA hH hK hd hu hm hi hp h.val h.isLt)
  rw [Fintype.card_fin,show (H:ℝ) * (δ/2/(H:ℝ)) = δ/2 by field_simp] at hb
  exact ⟨E,hE,hb,fun ω hw h hh => he ω hw ⟨h,hh⟩⟩

theorem row_integral_error {S : ℕ} (ν : Measure (Fin S)) [IsProbabilityMeasure ν] (q v : Fin S → ℝ)
    (B D : ℝ) (hb : 0 ≤ B) (hv : ∀ s, |v s| ≤ B) (hq : ∑ s, |ν.real {s} - q s| ≤ D) :
    |(∑ z, q z * v z) - ∫ z, v z ∂ν| ≤ B * D := by
  rw [integral_fintype Integrable.of_finite,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hb)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [smul_eq_mul,← sub_mul,abs_mul,abs_sub_comm,mul_comm]
  exact mul_le_mul_of_nonneg_right (hv z) (abs_nonneg _)

end BanditRLProof.RL.TabularExploration
