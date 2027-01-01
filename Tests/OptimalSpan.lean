import BanditRLProof.RL.OptimalSpan
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
namespace Tests.SpanCanary

/-- Any scalar predictor misses at least one of the two backup values by one sixth. -/
theorem shift_floor (w : Fin 1 → ℝ) :
    1/6 ≤ max |table scalarPair w (false,()) - 1| |table scalarPair w (true,()) - 3/2| := by
  norm_num [table,dotProduct,scalarPair]
  by_contra! h
  rcases h with ⟨ha,hb⟩
  rw [abs_lt] at ha hb
  linarith

/-- Coefficient five thirds attains this floor. -/
theorem shift_exact :
    let w : Fin 1 → ℝ := fun _ => 5/3
    max |table scalarPair w (false,()) - 1| |table scalarPair w (true,()) - 3/2| = 1/6 := by
  norm_num [table,dotProduct,scalarPair]

end Tests.SpanCanary
