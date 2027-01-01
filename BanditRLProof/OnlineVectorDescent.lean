import BanditRLProof.OnlineVectorSquare

/-!
Francesco Orabona, arXiv 1912.13213v10, Algorithm 2.2, Theorem 4.7 and Problem 4.2, pp. 20, 34, 37–38, 49.
Check the library policy and every legal feedback choice. The next decision projects a move toward the current target.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (project)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem vector_square_available {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (t : ℕ) :
    BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (vectorSquare z t) := by
  exact ⟨(vector_square_modulus z t _ V.convex).1,
    fun x _ => ⟨_, (vector_square_support z t x _).2 rfl⟩⟩

theorem vector_square_canonical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (x₁ : E) (hx : x₁ ∈ V.carrier) (T : ℕ) :
    LegalFeedback V guessSchedule (vectorSquare z) x₁ canonicalPolicy T := by
  exact oracle_feedback V _ _ x₁ _ hx T (canonicalPolicy_legal V)
    (fun t _ => vector_square_available V z t)

theorem vector_square_slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (x₁ : E)
    (p : SupportPolicy (E := E)) (T : ℕ)
    (hp : LegalFeedback V guessSchedule (vectorSquare z) x₁ p T) (t : ℕ) (ht : t < T) :
    selected V guessSchedule (vectorSquare z) x₁ p t = (2:ℝ) • (output V guessSchedule (vectorSquare z) x₁ p t - z t) := by
  exact (vector_square_support z t _ _).1 (hp t ht)

theorem vector_square_update {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (z : ℕ → E) (x₁ : E)
    (p : SupportPolicy (E := E)) (T : ℕ)
    (hp : LegalFeedback V guessSchedule (vectorSquare z) x₁ p T) (t : ℕ) (ht : t < T) :
    output V guessSchedule (vectorSquare z) x₁ p (t+1) =
      project V (output V guessSchedule (vectorSquare z) x₁ p t +
        (1 / ((t:ℝ)+1)) • (z t - output V guessSchedule (vectorSquare z) x₁ p t)) := by
  rw [output_succ, vector_square_slope V z x₁ p T hp t ht]
  congr 1
  rw [smul_smul, show guessSchedule t * 2 = 1 / ((t:ℝ)+1) by
    unfold guessSchedule
    field_simp]
  module

end BanditRL.OnlineSubgradientPolicy
