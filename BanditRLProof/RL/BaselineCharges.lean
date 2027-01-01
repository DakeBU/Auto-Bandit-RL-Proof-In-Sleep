import BanditRLProof.RL.BinaryPolicyScore

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112-115.
Lemma 9.6. A baseline read strictly before sampling yields integrable discounted charges with conditional mean zero at every fixed time.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.StochasticGradientBandit BanditRL.OnlineBetting
noncomputable section
namespace BanditRLProof.PolicyGradient

def stakeBefore (t : ℕ) (h : Fin t → Bool) : ℝ :=
  if ∀ i, h i = false then (4:ℝ)^t else 0

def charge {Ω : Type*} (c : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) : ℝ :=
  ((1:ℝ)/2)^t * stakeBefore t (past c t ω) * rowScore (c t ω)

theorem net_charge {Ω : Type*} (c : ℕ → Ω → Bool) (t : ℕ) :
    charge c t = netStep c (fun i h => ((1:ℝ)/2)^i * stakeBefore i h) t := by
  funext ω
  simp only [charge, netStep, (binary_score.2.2 _).2]

theorem predictable_charge {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i))
    (F : Filtration ℕ mΩ) (hp : ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance)
    (hfair : ∀ i, μ.real {ω | c i ω = true} = 1/2)
    (hind : ∀ i, Indep (MeasurableSpace.comap (c i) inferInstance) (F i) μ) (t : ℕ) :
    Measurable[F t] (fun ω => stakeBefore t (past c t ω)) ∧
    Integrable (charge c t) μ ∧
    μ[charge c t | F t] =ᵐ[μ] (fun _ => 0) ∧ (∫ ω, charge c t ω ∂μ) = 0 := by
  have h := predictable_net_step μ c hc F hp hfair hind
    (fun i h => ((1:ℝ)/2)^i * stakeBefore i h) t
  rw [net_charge]
  refine ⟨(predictable_net_step μ c hc F hp hfair hind stakeBefore t).1,
    h.2.2.1, h.2.2.2, ?_⟩
  rw [← integral_condExp (F.le t), integral_congr_ae h.2.2.2]
  simp

theorem prefix_charge {Ω : Type*} (c : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    (∑ t ∈ range n, charge c t ω) =
      1 - (if ∀ i < n, c i ω = false then (2:ℝ)^n else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∀ i, past c n ω i = false) ↔ (∀ i < n, c i ω = false) :=
      ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i.val i.isLt⟩
    have hx : (∀ i < n+1, c i ω = false) ↔
        (∀ i < n, c i ω = false) ∧ c n ω = false := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · intro h i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact h.1 i hlt
        · exact h.2
    rw [sum_range_succ, ih, charge, (binary_score.2.2 _).2, stakeBefore]
    simp only [he, hx]
    by_cases h : ∀ i < n, c i ω = false
    · have hpow : ((1:ℝ)/2)^n * 4^n = 2^n := by rw [← mul_pow]; norm_num
      rw [if_pos h, if_pos h, hpow]
      simp only [and_iff_right h]
      cases c n ω <;> simp [signedOutcome, pow_succ]
      ring
    · simp [h]

end BanditRLProof.PolicyGradient
