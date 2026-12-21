import BanditRLProof.RL.UniformNet

/-!
Agarwal et al., June 27, 2026. Lemma A.20, p. 199. The finite union step for measurable witness events, without
any independence requirement between the events for different features.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem simultaneous :
  ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (G : I → Ω → Prop),
    0 < p → p < 1 →
    (∀ i, ∀ q : ℝ, 0 < q → q < 1 → q = p / Fintype.card I →
      ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-q) ≤ μ E ∧ ∀ ω ∈ E, G i ω) →
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧ ∀ ω ∈ E, ∀ i, G i ω := by
  intro Ω I ms fi ne μ prob p G hp hp' h
  let q := p / (Fintype.card I : ℝ)
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hq : 0 < q := div_pos hp (zero_lt_one.trans_le hn)
  have hq' : q < 1 := (div_lt_one (zero_lt_one.trans_le hn)).mpr (hp'.trans_le hn)
  choose E hE hmass hgood using fun i => h i q hq hq' rfl
  have hf (i : I) : μ (E i)ᶜ ≤ ENNReal.ofReal q := by
    rw [prob_compl_eq_one_sub (hE i)]
    have ht := hmass i
    rw [ENNReal.ofReal_sub _ hq.le, ENNReal.ofReal_one, tsub_le_iff_right] at ht
    rw [tsub_le_iff_right,add_comm]
    exact ht
  obtain ⟨A,ha,hprob,hA⟩ := UniformNoise.finite_intersection μ p hp E hE hf
    (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨A,ha,hprob,fun ω hω i => hgood i _ ((hA ω hω).2 i)⟩

end BanditRLProof.RL.UniformLoss
