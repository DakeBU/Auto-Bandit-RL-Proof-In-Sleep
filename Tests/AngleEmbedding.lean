import BanditRLProof.RL.AngleEmbedding
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleEmbeddingCanary

open BanditRLProof.RL.AngularLower

theorem cosine_slot (a : Fin 2 → ℝ) :
    pairVector 5 a (pairSlots 5 (.inl (.inl 1))) = Real.cos (a 1) :=
  pair_first 5 a 1

theorem sine_slot (a : Fin 2 → ℝ) :
    pairVector 5 a (pairSlots 5 (.inl (.inr 0))) = Real.sin (a 0) :=
  pair_second 5 a 0

theorem padding_slot (a : Fin 2 → ℝ) :
    pairVector 5 a (pairSlots 5 (.inr 0)) = 0 :=
  pair_unused 5 a 0

theorem index_order :
    pairSlots 5 (.inl (.inl 1)) = 1 ∧ pairSlots 5 (.inl (.inr 0)) = 2 ∧
      pairSlots 5 (.inr 0) = 4 := by decide

theorem no_padding : IsEmpty (Fin (6%2)) := by exact inferInstanceAs (IsEmpty (Fin 0))

theorem measurable_actions : Measurable (pairVector 5) :=
  (pair_vector_continuous 5).measurable

end Tests.AngleEmbeddingCanary
