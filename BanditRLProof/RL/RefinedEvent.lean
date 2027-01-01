import BanditRLProof.RL.UniformCharge
import BanditRLProof.RL.RefinedEpisode
import BanditRLProof.RL.TabularUCBVI
import BanditRLProof.RL.TabularCharges

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80, 84.
Split the failure budget while keeping the planning bonus at its original confidence level.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def refinedPrice {S A : ℕ} (H K : ℕ) (δ : ℝ)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) : ℕ → Fin S × Fin A → ℝ :=
  refinedCost H K k δ x a (fun h p =>
    tabularPenalty S H 10 (refinedLog S A H K δ) (stageVisits x a h k p))

theorem half_refined_log (S A H K : ℕ) (δ : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    refinedLog S A H K (δ/2) ≤ 2 * refinedLog S A H K δ := by
  have ht := (refined_budget S A H K δ hS hA hH hK hd hu).2.2.2
  have e : refinedLog S A H K (δ/2) = Real.log 2 + refinedLog S A H K δ := by
    unfold refinedLog
    rw [show 2 * (S:ℝ)^2 * A * H * K / (δ/2) =
        2 * (2 * (S:ℝ)^2 * A * H * K / δ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  linarith only [e,ht]

theorem split_remainder (S A H K : ℕ) (δ : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) (n : ℕ) :
    rowCorrection H S (refinedLog S A H K (δ/2)) n ≤
      tabularPenalty S H 10 (refinedLog S A H K δ) n := by
  have h := half_refined_log S A H K δ hS hA hH hK hd hu
  unfold rowCorrection tabularPenalty
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 5 * (H:ℝ)^2 * S)).trans_eq ?_
  ring

theorem refined_event {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
        ∀ k < K, ∀ π, greedyEpisode H K δ M x a k π →
          envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
            Real.exp 1 * ∑ h ∈ range H, ∫ p, refinedPrice H K δ x a k h p
              ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  have hA : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
  obtain ⟨F,hF,bF,f⟩ := lemma_6_3 H K δ M μ X hS hH hK hd hu hm hi hp
  obtain ⟨U,hU,bU,u⟩ := uniform_charges H K (δ/2) M μ X hS hA hH hK
    (by positivity) (by linarith only [hu]) hm hi hp
  let B := Fᶜ ∪ Uᶜ
  have hB : MeasurableSet B := hF.compl.union hU.compl
  refine ⟨Bᶜ,hB.compl,?_,?_⟩
  · have hmass : μ.real B ≤ μ.real Fᶜ + μ.real Uᶜ := measureReal_union_le _ _
    linarith only [hmass,bF,bU,probReal_add_probReal_compl (μ := μ) hF,
      probReal_add_probReal_compl (μ := μ) hU,probReal_add_probReal_compl (μ := μ) hB]
  intro ω hw x a hr k hk π hg
  have fw : ω ∈ F := by by_contra h; exact hw (Or.inl h)
  have uw : ω ∈ U := by by_contra h; exact hw (Or.inr h)
  have ht : targetAccuracy H K k δ M x a :=
    fun j hj p hn w => f ω fw x a hr j hj k hk p hn w
  let c := fun j p => tabularPenalty S H 10 (refinedLog S A H K δ) (stageVisits x a j k p)
  have hc (j : ℕ) (_ : j < H) (p : Fin S × Fin A) : 0 ≤ c j p :=
    penalty_nonnegative S A H K δ 10 hS hA hH hK hd hu (by norm_num) _
  refine greedy_episode_cost M x a H K k δ hH hk hd hu ht s₀ π c hc hg ?_
  intro j hj p w hn hs v hv
  exact (u ω uw x a hr j hj k hk p w hn hs v hv).trans
    (add_le_add le_rfl (split_remainder S A H K δ hS hA hH hK hd hu _))

end BanditRLProof.RL.TabularExploration
