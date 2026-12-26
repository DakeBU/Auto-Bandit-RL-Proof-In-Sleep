import BanditRLProof.RL.BaselineExchange
import Tests.OnlineSignedStakes
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Tests.BaselineExchangeCanary

open BanditRLProof.PolicyGradient Tests.OnlineFairSignCanary Tests.OnlineSignedStakesCanary BanditRL.OnlineBetting

abbrev Tape := ℕ → Bool
def bitScore (t : ℕ) (ω : Tape) := signedOutcome (toss t ω)
def offset (t : ℕ) (_ : Tape) : ℝ := if t = 0 then 2 else 0

theorem bit_score_norm (t : ℕ) (ω : Tape) : ‖bitScore t ω‖ = 1 := by
  unfold bitScore
  cases toss t ω <;> norm_num [signedOutcome]

theorem offset_known (F : Filtration ℕ (inferInstance : MeasurableSpace Tape)) (t : ℕ) :
    StronglyMeasurable[F t] (offset t) :=
  stronglyMeasurable_const

theorem bit_history :
    ∃ F : Filtration ℕ (inferInstance : MeasurableSpace Tape),
      (∀ i, F i = MeasurableSpace.comap (past toss i) inferInstance) ∧
      (∀ t, Integrable (bitScore t) law) ∧
      ∀ t, law[bitScore t | F t] =ᵐ[law] (fun _ => 0) := by
  obtain ⟨F, hp⟩ := past_filtration toss measurable_toss
  have hi (i : ℕ) : Indep (MeasurableSpace.comap (toss i) inferInstance) (F i) law := by
    rw [hp i]
    exact full_past i
  have h := predictable_net_step law toss measurable_toss F hp fairness hi (fun _ _ => 1)
  have e (t : ℕ) : netStep toss (fun _ _ => 1) t = bitScore t := by
    funext ω
    simp [netStep, bitScore]
  simp_rw [e] at h
  exact ⟨F, hp, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩

theorem bit_zero (t : ℕ) : (∫ ω, bitScore t ω ∂law) = 0 := by
  obtain ⟨F,_,_,hz⟩ := bit_history
  rw [← integral_condExp (F.le t), integral_congr_ae (hz t)]
  simp

theorem offset_mean (t : ℕ) : (∫ ω, offset t ω • bitScore t ω ∂law) = 0 := by
  obtain ⟨F,_,hi,hz⟩ := bit_history
  exact (centered_product law F t (offset t) (bitScore t) (offset_known F t)
    (hi t) (hz t) ((hi t).smul (if t = 0 then (2:ℝ) else 0))).2

theorem sign_series :
    Integrable (fun ω => ∑' t, ((1:ℝ)/2)^t * bitScore t ω) law ∧
      (∫ ω, ∑' t, ((1:ℝ)/2)^t * bitScore t ω ∂law) = 0 := by
  obtain ⟨_,_,hi,_⟩ := bit_history
  refine (absolute_exchange law (fun t ω => ((1:ℝ)/2)^t * bitScore t ω)
    (fun t => (hi t).const_mul _) ?_ ?_).2
  · have e (t : ℕ) : 0 ≤ ((1:ℝ)/2)^t := by positivity
    simpa only [norm_mul, bit_score_norm, mul_one, Real.norm_of_nonneg (e _),
      integral_const, probReal_univ, one_smul] using
      (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))
  · intro t
    rw [integral_const_mul, bit_zero, mul_zero]

end Tests.BaselineExchangeCanary
