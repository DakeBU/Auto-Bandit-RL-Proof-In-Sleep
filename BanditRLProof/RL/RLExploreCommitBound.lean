import BanditRLProof.RL.RLExplorationCost
/-!
Agarwal et al., June 27, 2026, Section 5.1.1, p. 64. Algorithm 3 and a corrected form of Proposition 5.1.
Use the actual integer exploration length and a positive lower bound on the gaps.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Equal exploration counts, a maximizing empirical arm and a constant suffix. -/
def exploreCommit {K : ℕ} (m T : ℕ) (ω : ArmRewardStream K)
    (x : ActionTrace (Fin K)) (b : Fin K) : Prop :=
  (∀ a, pullCount x a (m*K) = m) ∧
  (∀ a, realEmpiricalMean x (rewardFromArmStream (fun _ => x) id ω) a (m*K) ≤
    realEmpiricalMean x (rewardFromArmStream (fun _ => x) id ω) b (m*K)) ∧
  (∀ t, m*K ≤ t → t < T → x t = b)

/-- First maximizing empirical arm after m pulls per arm. -/
def selectedArm {K : ℕ} (hK : 0 < K) (m : ℕ) (ω : ArmRewardStream K) :=
  ETC.realArgmaxCommit hK (fun a => armPrefixEmpiricalMean a m ω)

theorem threshold_radius {K m : ℕ} {δ d : ℝ}
    (hK : 0 < K) (hd : 0 < δ) (hd1 : δ < 1) (hdp : 0 < d)
    (hm : sampleThreshold K δ d ≤ m) : 0 < m ∧ bookRadius K δ m ≤ d/2 := by
  have hkr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hl : 0 < Real.log (2 * (K:ℝ) / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hd]
    linarith
  unfold sampleThreshold at hm
  have hmr : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  refine ⟨by exact_mod_cast hmr, ?_⟩
  rw [bookRadius, Real.sqrt_le_iff, div_le_iff₀ hmr]
  rw [div_le_iff₀ (by positivity)] at hm
  exact ⟨by positivity, by linarith⟩

theorem empirical_prefix {K m : ℕ} (ω : ArmRewardStream K)
    (x : ActionTrace (Fin K)) (a : Fin K) (h : pullCount x a (m*K) = m) :
    realEmpiricalMean x (rewardFromArmStream (fun _ => x) id ω) a (m*K) =
      armPrefixEmpiricalMean a m ω := by
  unfold realEmpiricalMean
  rw [sumRewards_rewardFromArmStream_eq_armPrefixSum (fun _ => x) id ω a (m*K)]
  dsimp only [id_eq]
  rw [h]
  rfl

theorem identify {K : ℕ} {μ s : Fin K → ℝ} {u b : Fin K} {d : ℝ}
    (hg : ∀ a, a ≠ u → d ≤ μ u - μ a)
    (he : ∀ a, |s a - μ a| < d/2)
    (hb : s u ≤ s b) : b = u := by
  by_contra h
  linarith [(abs_lt.mp (he u)).1, (abs_lt.mp (he b)).2, hg b h]

theorem explore_bound :
  ∀ {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ {δ d : ℝ}, 0 < δ → δ < 1 → 0 < d → ∀ (u : Fin K),
    (∀ a, a ≠ u → d ≤ realKernelMean ν u - realKernelMean ν a) →
    ∀ {m T : ℕ}, sampleThreshold K δ d ≤ m → m*K ≤ T →
    armStreamMeasure ν {ω | ∃ (x : ActionTrace (Fin K)) (b : Fin K),
      exploreCommit m T ω x b ∧
      ¬(b = u ∧ realKernelRegret ν x T = (m:ℝ) * ∑ a, realKernelGap ν a)} ≤
        ENNReal.ofReal δ := by
  intro K ν _ hb δ d hd hd1 hdp u hg m T hm ht
  have hK := Nat.zero_lt_of_lt u.isLt
  obtain ⟨hp, hr⟩ := threshold_radius hK hd hd1 hdp hm
  refine le_trans (measure_mono ?_) (fixed_confidence ν hb hd hd1 hK hp)
  rintro ω ⟨x, b, ⟨hc, hs, hx⟩, hfail⟩
  by_contra hn
  apply hfail
  have herr : ∀ a, |armPrefixEmpiricalMean a m ω - realKernelMean ν a| < d/2 :=
    fun a => lt_of_lt_of_le (lt_of_not_ge fun he => hn ⟨a, he⟩) hr
  have hsel := hs u
  rw [empirical_prefix ω x u (hc u), empirical_prefix ω x b (hc b)] at hsel
  have heq : b = u := identify (s := fun a => armPrefixEmpiricalMean a m ω) hg herr hsel
  refine ⟨heq, exact_cost (realKernelMean ν) b x ?_ ht hc hx⟩
  intro a
  rw [heq]
  by_cases ha : a = u
  · exact le_of_eq (congrArg _ ha)
  · exact sub_nonneg.mp (hdp.le.trans (hg a ha))

theorem round_robin_path {K : ℕ} (hK : 0 < K) (m T : ℕ) (ω : ArmRewardStream K) :
    exploreCommit m T ω (ETC.actionWithCommit ⟨hK, m⟩ (selectedArm hK m ω))
      (selectedArm hK m ω) := by
  let b := selectedArm hK m ω
  have hc := ETC.pullCount_actionWithCommit_explorationPulls_mul_K_eq (K := K) ⟨hK, m⟩ b
  refine ⟨hc, ?_, fun t ht _ => ETC.actionWithCommit_eq_commitArm_of_ge _ _ ht⟩
  intro a
  rw [empirical_prefix (m := m) ω _ a (hc a), empirical_prefix (m := m) ω _ b (hc b)]
  exact ETC.realArgmaxCommit_spec hK (fun j => armPrefixEmpiricalMean j m ω) a

theorem round_robin_bound :
  ∀ {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ {δ d : ℝ}, 0 < δ → δ < 1 → 0 < d → ∀ (u : Fin K),
    (∀ a, a ≠ u → d ≤ realKernelMean ν u - realKernelMean ν a) →
    ∀ {m T : ℕ}, sampleThreshold K δ d ≤ m → m*K ≤ T →
    ∀ hK : 0 < K, armStreamMeasure ν {ω |
      let b := selectedArm hK m ω
      ¬(b = u ∧ realKernelRegret ν (ETC.actionWithCommit ⟨hK, m⟩ b) T =
        (m:ℝ) * ∑ a, realKernelGap ν a)} ≤ ENNReal.ofReal δ := by
  intro K ν _ hb δ d hd hd1 hdp u hg m T hm ht hK
  refine le_trans (measure_mono ?_) (explore_bound ν hb hd hd1 hdp u hg hm ht)
  exact fun ω h => ⟨_, _, round_robin_path hK m T ω, h⟩

end BanditRLProof.RL.Exploration
