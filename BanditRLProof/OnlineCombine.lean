import BanditRLProof.OnlineLinearization

/-! Orabona (v10), §§13.4–13.5. Both learners see the same linear feedback
after play. With a fixed offset the support must be taken at the shifted play. -/

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineConvex
noncomputable section
namespace BanditRL.OnlineCombine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def linearCost (A : LinearPolicy (E := E)) (g : ℕ → E) (u : E) (T : ℕ) :=
  comparatorRegret (fun t => linearLoss (g t)) (linearRun A g) u T

def translated (A : LinearPolicy (E := E)) (c : E) : LinearPolicy (E := E) :=
  fun t h => A t h + c

def pair (A B : LinearPolicy (E := E)) : LinearPolicy (E := E) :=
  fun t h => A t h + B t h

/-- Proposition 13.10, assuming the support inequalities along the played path. -/
theorem at_shift (A : LinearPolicy (E := E)) (g : ℕ → E) (T : ℕ)
    (loss : ℕ → E → ℝ) (c : E)
    (hg : ∀ t < T, g t ∈ SourceSubdifferential
      (fun x => (loss t x : EReal)) (linearRun (translated A c) g t)) (u : E) :
    comparatorRegret loss (linearRun (translated A c) g) u T ≤
        ∑ t ∈ range T, inner ℝ (g t) (linearRun A g t + c - u) ∧
      (∑ t ∈ range T, inner ℝ (g t) (linearRun A g t + c - u)) =
        linearCost A g (u-c) T := by
  constructor
  · rw [comparatorRegret_eq_sum]
    apply sum_le_sum
    intro t ht
    have h := hg t (mem_range.mp ht) u
    rw [← EReal.coe_add,EReal.coe_le_coe_iff] at h
    change loss t (linearRun A g t + c) - loss t u ≤ _
    change loss t (linearRun A g t + c) + inner ℝ (g t) (u - (linearRun A g t + c)) ≤ loss t u at h
    rw [← neg_sub,inner_neg_right] at h
    linarith
  · rw [linearCost,comparatorRegret_eq_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [linearLoss_gap,show linearRun A g t + c - u = linearRun A g t - (u-c) by abel]

/-- Theorem 13.11, additive regret for each comparator split. -/
theorem exact_split (A B : LinearPolicy (E := E)) (g : ℕ → E) (T : ℕ)
    (u v w : E) (h : u = v+w) : linearCost (pair A B) g u T =
      linearCost A g v T + linearCost B g w T := by
  simp only [linearCost,comparatorRegret_eq_sum,linearLoss_gap,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [show linearRun (pair A B) g t - u =
      (linearRun A g t - v) + (linearRun B g t - w) by
        change linearRun A g t + linearRun B g t - u = _
        rw [h]
        abel,inner_add_right]

/-- The minimum is attained even at the two endpoint splits. Their origin
costs give the common fee for comparison with either learner. -/
theorem pair_regret (A B : LinearPolicy (E := E)) (g : ℕ → E) (T : ℕ) :
  (∀ u, IsLeast {r | ∃ v w, u = v+w ∧ r = linearCost A g v T + linearCost B g w T}
      (linearCost (pair A B) g u T)) ∧
  (∀ ε : ℝ, linearCost A g 0 T ≤ ε → linearCost B g 0 T ≤ ε →
    ∀ u, linearCost (pair A B) g u T ≤ ε + min (linearCost A g u T) (linearCost B g u T)) := by
  constructor
  · intro u
    refine ⟨⟨u,0,(add_zero _).symm,exact_split A B g T _ _ _ (add_zero _).symm⟩,?_⟩
    rintro _ ⟨v,w,h,rfl⟩
    exact (exact_split A B g T _ _ _ h).le
  · intro ε ha hb u
    rw [min_def]
    split
    · rw [exact_split A B g T u u 0 (add_zero _).symm, add_comm ε]
      exact add_le_add le_rfl hb
    · rw [exact_split A B g T u 0 u (zero_add _).symm]
      exact add_le_add ha le_rfl

end BanditRL.OnlineCombine
