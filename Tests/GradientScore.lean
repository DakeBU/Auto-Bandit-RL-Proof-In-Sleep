import BanditRLProof.RL.GradientScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.GradientScoreCanary

open BanditRLProof.PolicyGradient

def coinAt (z : ℝ) : Measure Bool :=
  ENNReal.ofReal (binaryPolicy z true) • Measure.dirac true +
    ENNReal.ofReal (binaryPolicy z false) • Measure.dirac false

instance coinAt_prob (z : ℝ) : IsProbabilityMeasure (coinAt z) := by
  obtain ⟨hp,hs⟩ := binary_score.1 z
  constructor
  simp only [coinAt, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (hp true).le (hp false).le]
  rw [Fintype.sum_bool] at hs
  simp [hs]

def actor {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] (v u : Θ) : Kernel Unit Bool :=
  Kernel.const _ (coinAt (inner ℝ v u))

instance actor_markov {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] (v u : Θ) :
    IsMarkovKernel (actor v u) := by unfold actor; infer_instance

theorem actor_mass {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] (v u : Θ) (x : Unit × Bool) :
    (actor v u x.1).real {x.2} = binaryPolicy (inner ℝ v u) x.2 := by
  have hp := (binary_score.1 (inner ℝ v u)).1
  rcases x with ⟨⟨⟩,_|_⟩ <;> simp [actor, coinAt, Measure.real,
    ENNReal.toReal_ofReal (hp true).le, ENNReal.toReal_ofReal (hp false).le]

theorem smooth_actor {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v u : Θ) (x : Unit × Bool) :
    DifferentiableAt ℝ (fun t => (actor v t x.1).real {x.2}) u := by
  simp_rw [actor_mass]
  exact (binary_score.2.1 x.2 _).comp u (InnerProductSpace.toDual ℝ Θ v).differentiableAt

theorem balanced_actor {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] (v : Θ) (x : Unit × Bool) :
    (actor v 0 x.1).real {x.2} = 1/2 := by
  rw [actor_mass, inner_zero_right]
  exact (binary_score.2.2 x.2).1

theorem opposite_vectors {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ) (x : Unit × Bool) :
    scoreVector (actor v) 0 x = BanditRL.OnlineBetting.signedOutcome x.2 • v := by
  have h := log_gradient (actor v) 0 x (smooth_actor v 0 x)
    (by rw [balanced_actor]; norm_num)
  apply h.unique
  simp_rw [actor_mass]
  have hl : HasDerivAt (fun z => Real.log (binaryPolicy z x.2))
      (BanditRL.OnlineBetting.signedOutcome x.2) 0 := by
    rw [← (binary_score.2.2 x.2).2]
    exact ((binary_score.2.1 x.2 0).log (binary_score.1 0 |>.1 x.2).ne').hasDerivAt
  have hi := (InnerProductSpace.toDual ℝ Θ v).hasFDerivAt (x := (0:Θ))
  rw [hasGradientAt_iff_hasFDerivAt]
  have ht : HasDerivAt (fun z => Real.log (binaryPolicy z x.2))
      (BanditRL.OnlineBetting.signedOutcome x.2) (InnerProductSpace.toDual ℝ Θ v 0) := by
    simpa using hl
  simpa [Function.comp_def] using ht.comp_hasFDerivAt (0:Θ) hi

def fixedAction (_ : ℝ) : Kernel Unit Bool := Kernel.const _ (Measure.dirac false)

instance fixed_action_markov (z) : IsMarkovKernel (fixedAction z) := by
  unfold fixedAction
  infer_instance

theorem absent_vector : scoreVector fixedAction 1 ((),true) = 0 := by
  apply score_vector_absent
  simp [fixedAction, Measure.real]

end Tests.GradientScoreCanary
