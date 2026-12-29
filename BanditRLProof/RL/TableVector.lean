import BanditRLProof.RL.BarrierStationarity
import BanditRLProof.RL.AscentMinimum
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 116, 121–124.
Use the state-action pair as the vector index. The conversion preserves the Euclidean magnitude, coordinate lines and the objective range.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def tableVector {S A : Type*} [Fintype S] [Fintype A] (θ : S → A → ℝ) : EuclideanSpace ℝ (S × A) :=
  WithLp.toLp 2 (fun i => θ i.1 i.2)

def tableObjective {S A : Type*} [Fintype S] [Fintype A] (J : (S → A → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (S × A)) : ℝ :=
  J (fun s a => x (s,a))

theorem table_vector_norm {S A : Type*} [Fintype S] [Fintype A] (θ : S → A → ℝ) :
    ‖tableVector θ‖ = tableMagnitude θ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [tableVector, tableMagnitude, Real.norm_eq_abs]

theorem vector_coordinate_line {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (s : S) (a : A) (t : ℝ) :
    tableVector (θ + t • logitUnit s a) =
      tableVector θ + t • EuclideanSpace.single (s,a) (1 : ℝ) := by
  ext ⟨u,b⟩
  by_cases hu : u = s
  · subst u
    by_cases hb : b = a
    · subst b
      simp [tableVector, logitUnit]
    · simp [tableVector, logitUnit, hb]
  · simp [tableVector, logitUnit, hu]

theorem table_objective_range {S A : Type*} [Fintype S] [Fintype A] (J : (S → A → ℝ) → ℝ) :
    Set.range (tableObjective J) = Set.range J := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun s a => x (s,a), rfl⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨tableVector θ, rfl⟩

end BanditRLProof.PolicyGradient
