import BanditRLProof.RL.StochasticGain

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 116–117.
The prefix starts at a fixed point and follows the recursion almost surely. Induction yields square integrability at the terminal iterate and the telescoping bound for every finite horizon.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace BanditRLProof.PolicyGradient

def stochasticPrefix {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) (J : E → ℝ) (x₀ : E) (θ G : ℕ → Ω → E) (η σ : ℝ) (T : ℕ) : Prop :=
  (θ 0 =ᵐ[μ] fun _ => x₀) ∧ (∀ t ≤ T, Measurable (θ t)) ∧
  ∀ t < T, Measurable (G t) ∧
    (θ (t+1) =ᵐ[μ] fun w => θ t w + η • G t w) ∧
    (μ[G t | MeasurableSpace.comap (θ t) inferInstance] =ᵐ[μ] fun w => gradient J (θ t w)) ∧
    noiseBound μ (MeasurableSpace.comap (θ t) inferInstance)
      (fun w => G t w - gradient J (θ t w)) σ

theorem stochastic_budget {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    {η σ : ℝ} (he : 0 < η) (hl : η ≤ 1 / β)
    (x₀ : E) (θ G : ℕ → Ω → E) (T : ℕ)
    (hp : stochasticPrefix μ J x₀ θ G η σ T) :
    MemLp (θ T) 2 μ ∧
      η / 2 * (∑ t ∈ range T, ∫ w, ‖gradient J (θ t w)‖^2 ∂μ) ≤
        (∫ w, J (θ T w) ∂μ) - J x₀ + β * η^2 * T / 2 * σ^2 := by
  induction T with
  | zero =>
    refine ⟨(memLp_congr_ae hp.1).mpr (memLp_const _),?_⟩
    have h : (fun w => J (θ 0 w)) =ᵐ[μ] fun _ => J x₀ :=
      hp.1.mono fun _ hw => congrArg J hw
    simp [integral_congr_ae h]
  | succ t ih =>
    have hp' : stochasticPrefix μ J x₀ θ G η σ t :=
      ⟨hp.1,fun i hi => hp.2.1 i (by omega),fun i hi => hp.2.2 i (by omega)⟩
    obtain ⟨hm,h⟩ := ih hp'
    obtain ⟨hg,hu,hc,hn⟩ := hp.2.2 t (Nat.lt_succ_self t)
    obtain ⟨hy,hy'⟩ := expected_ascent μ hb hs he hl (θ t) (G t) (θ (t+1))
      (hp'.2.1 t le_rfl) (hp.2.1 _ le_rfl) hm hg hu hc hn
    refine ⟨hy,?_⟩
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [h,hy']

end BanditRLProof.PolicyGradient
