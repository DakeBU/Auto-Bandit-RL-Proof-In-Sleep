import BanditRLProof.RL.SignTesting
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.FixedRegression
namespace Tests.SignCanary

/-- At the touching radius, even an empty observation sequence suffices. -/
theorem no_draw :
    ∃ T : (Fin 0 → Bool) → Measure ℝ, (∀ ω, T ω = Measure.dirac (1/2)) ∧
      successAt 0 0 (1/2) T = 1 ∧ successAt (1/256) 1 (1/2) T = 1 := by
  exact half_success 0 (1/256) (by norm_num)

/-- With radius one quarter, a bias of one in 256 needs more than 32768 signs. -/
theorem quarter_cost {n : ℕ} (T : (Fin n → Bool) → Measure ℝ)
    (hT : ∀ ω, IsProbabilityMeasure (T ω))
    (h0 : 9/10 ≤ successAt 0 0 (1/4) T)
    (h1 : 9/10 ≤ successAt (1/256) 1 (1/4) T) : 32768 < n := by
  have h := sign_cost (1/256) (1/4) T hT (by norm_num) (by norm_num) (by norm_num) h0 h1
  have h' : (32768:ℝ) < n := by linarith
  exact_mod_cast h'

end Tests.SignCanary
