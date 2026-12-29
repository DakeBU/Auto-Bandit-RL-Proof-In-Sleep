import BanditRLProof.Algorithms.UCBArmStreamTail
import BanditRLProof.RealKernelRegretPullCount
/-!
Agarwal et al., June 27, 2026, Section 5.1, pp. 63–65. Fixed and simultaneous concentration under the product reward law.
The bad events include equality. Arbitrary traces are covered in outer measure.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Two-sided radius with a budget for B tests and n pulls. -/
def bookRadius (B : ℕ) (δ : ℝ) (n : ℕ) :=
  Real.sqrt (2 * Real.log (2 * (B:ℝ) / δ) / n)

theorem radius_eq {B n : ℕ} (hn : 0 < n) (δ : ℝ) :
    bookRadius B δ n = armPrefixAverageConfidenceRadius 1 n (δ / B) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold bookRadius armPrefixAverageConfidenceRadius
    Concentration.subGaussianAverageConfidenceRadius
    Concentration.subGaussianSumConfidenceRadius
  simp only [nsmul_eq_mul, mul_one, NNReal.coe_natCast, div_div_eq_mul_div]
  conv_rhs => arg 2; rw [← Real.sqrt_sq hp.le]
  rw [← Real.sqrt_div' _ (sq_nonneg (n:ℝ))]
  congr 1
  field_simp

theorem prefix_tail {K B n : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν]
    (a : Fin K) (hb : ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) (hB : 0 < B) (hn : 0 < n) :
    armStreamMeasure ν {ω | bookRadius B δ n ≤
      |armPrefixEmpiricalMean a n ω - realKernelMean ν a|} ≤ ENNReal.ofReal (δ / B) := by
  have h : Concentration.intervalVarianceProxy (-1) 1 = 1 := by
    apply NNReal.eq
    norm_num [Concentration.intervalVarianceProxy, Real.norm_eq_abs]
  have hmgf := Concentration.boundedCentered_hasSubgaussianMGF_of_mem_Icc_integral_eq
    (ν a) (X := id) (mean := realKernelMean ν a) aemeasurable_id hb rfl
  rw [h] at hmgf
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  simp_rw [radius_eq hn]
  exact measure_armPrefixAverageConfidenceRadius_le_abs_empiricalMean_sub ν a _ 1
    hmgf n hn one_ne_zero _ (by positivity) (by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact hd1.le.trans hB')

theorem prefix_family {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν]
    (hb : ∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    {I : Type} [Fintype I] [Nonempty I] (a : I → Fin K) (n : I → ℕ)
    (hn : ∀ i, 0 < n i) :
    armStreamMeasure ν {ω | ∃ i : I, bookRadius (Fintype.card I) δ (n i) ≤
      |armPrefixEmpiricalMean (a i) (n i) ω - realKernelMean ν (a i)|} ≤ ENNReal.ofReal δ := by
  classical
  let E (i : I) := {ω | bookRadius (Fintype.card I) δ (n i) ≤
      |armPrefixEmpiricalMean (a i) (n i) ω - realKernelMean ν (a i)|}
  refine le_trans (measure_mono ?_)
    (ProbabilityUnionBound.measure_biUnion_finset_le_of_uniform
      (armStreamMeasure ν) univ univ_nonempty δ E ?_)
  · rintro ω ⟨i, hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, mem_univ _, hi⟩
  · intro i _
    exact prefix_tail ν (a i) (hb _) hd hd1 Fintype.card_pos (hn i)

theorem fixed_confidence :
  ∀ {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ {δ : ℝ}, 0 < δ → δ < 1 → 0 < K → ∀ {m : ℕ}, 0 < m →
    armStreamMeasure ν {ω | ∃ a : Fin K,
      bookRadius K δ m ≤ |armPrefixEmpiricalMean a m ω - realKernelMean ν a|} ≤
        ENNReal.ofReal δ := by
  intro K ν _ hb δ hd hd1 hK m hm
  letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  simpa using prefix_family ν hb hd hd1 (id : Fin K → Fin K) (fun _ => m) (fun _ => hm)

theorem all_prefixes :
  ∀ {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ {δ : ℝ}, 0 < δ → δ < 1 → 0 < K → ∀ (T : ℕ),
    armStreamMeasure ν {ω | ∃ a : Fin K, ∃ n : ℕ, 0 < n ∧ n ≤ T ∧
      bookRadius (T*K) δ n ≤ |armPrefixEmpiricalMean a n ω - realKernelMean ν a|} ≤
        ENNReal.ofReal δ := by
  intro K ν _ hb δ hd hd1 hK T
  cases T with
  | zero => simp
  | succ T =>
    letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
    have h := prefix_family ν hb hd hd1 (Prod.snd : Fin (T+1) × Fin K → Fin K)
      (fun i => i.1.val + 1) (fun _ => Nat.succ_pos _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    refine le_trans (measure_mono ?_) h
    rintro ω ⟨a, n, hn, ht, he⟩
    cases n with
    | zero => omega
    | succ n => exact ⟨(⟨n, by omega⟩, a), he⟩

theorem observed_confidence :
  ∀ {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ {δ : ℝ}, 0 < δ → δ < 1 → 0 < K → ∀ (T : ℕ)
      (x : ArmRewardStream K → ActionTrace (Fin K)), (∀ ω (a : Fin K), x ω a.val = a) →
    armStreamMeasure ν {ω | ∃ t : ℕ, K ≤ t ∧ t < T ∧ ∃ a : Fin K,
      bookRadius (T*K) δ (pullCount (x ω) a t) ≤
        |realEmpiricalMean (x ω) (rewardFromArmStream x id ω) a t - realKernelMean ν a|} ≤
          ENNReal.ofReal δ := by
  intro K ν _ hb δ hd hd1 hK T x hx
  refine le_trans (measure_mono ?_) (all_prefixes ν hb hd hd1 hK T)
  rintro ω ⟨t, ht, hT, a, ha⟩
  refine ⟨a, pullCount (x ω) a t,
    pullCount_pos_of_eq_before _ _ (a.isLt.trans_le ht) (hx ω a),
    (pullCount_le_time _ _ _).trans hT.le, ?_⟩
  rw [realEmpiricalMean, sumRewards_rewardFromArmStream_eq_armPrefixSum] at ha
  exact ha

end BanditRLProof.RL.Exploration
