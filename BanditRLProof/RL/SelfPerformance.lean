import BanditRLProof.RL.SignedErrors
import BanditRLProof.RL.RealizedRank
import BanditRLProof.RL.OptimisticValue
import BanditRLProof.RL.RecommendedRound

/-!
Agarwal et al., June 27, 2026. Lemma 8.16, p. 105. Control each policy gap by absolute
diagonal errors and relate them to the inner products in the rank assumption.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The rank hypothesis at a point start, with true selecting V and false selecting Q. -/
def modeRank {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (useV : Bool) (M : Model S A) (s : S) (H d : ℕ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) : Prop :=
  if useV then vRank M (Measure.dirac s) H d q π
  else qRank M (Measure.dirac s) H d q π

theorem mode_centered {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H d : ℕ) (q : G → ℕ → S × A → ℝ)
    (π : G → ℕ → S → A) (z : G) (hz : realizes M H (q z))
    (hr : modeRank useV M s H d q π) :
    centeredBound H d (modeError useV M s H q π) z := by
  obtain ⟨hv,hq⟩ := realized_rank M (Measure.dirac s) H d q π z hz
  cases useV
  · exact hq hr
  · exact hv hr

theorem mode_signed {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H d : ℕ) (q : G → ℕ → S × A → ℝ)
    (π : G → ℕ → S → A) (g : G) (hc : consistent H (q g) (π g))
    (hr : modeRank useV M s H d q π) :
    predicted H (q g) 0 s - returnAt M H (π g) hc.1 0 s =
      ∑ h ∈ Finset.range H, modeError useV M s H q π h g g := by
  have hi (h : ℕ) (hh : h < H) :
      Integrable (Function.uncurry (residual M H h (q g)))
        (observationLaw M (Measure.dirac s) h (π g) (π g)) := by
    cases useV <;> simp only [modeRank,Bool.false_eq_true,if_false,if_true] at hr <;>
      exact hr.2.2.1 h hh g g
  obtain ⟨hq,hv⟩ := signed_errors M s H (π g) (q g) hc hi
  cases useV
  · exact hq
  · exact hv

theorem self_performance :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H T d : ℕ) (ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (f : ℕ → G)
    (e : ℕ → ℕ → G → ℝ) (z : G) (hc : ∀ g, consistent H (q g) (π g)),
    0 < H → realizes M H (q z) → modeRank useV M s H d q π →
    accurate H T ε e (modeError useV M s H q π) f →
    (∀ t < T, optimistic H (Real.sqrt T * ε) (fun g => predicted H (q g) 0 s) e t (f t)) →
    let E := modeError useV M s H q π
    centeredBound H d E z ∧
    ∀ t < T, envelope (atStage M H 0) s - returnAt M H (π (f t)) (hc (f t)).1 0 s ≤
      diagonalSum H E (f t) ∧
    ∀ X W : ℕ → G → EuclideanSpace ℝ (Fin d),
      (∀ h < H, ∀ a b, E h a b = ⟪X h a,W h b⟫) →
      diagonalSum H E (f t) = ∑ h ∈ Finset.range H, |⟪X h (f t),W h (f t)⟫| := by
  intro G S A _ _ _ b M s H T d ε q π f e z hc hH hz hr ha ho E
  have hv := (optimistic_value b M s H T ε q π f e z hH hc hz ha).2 ho
  refine ⟨mode_centered b M s H d q π z hz hr,?_⟩
  intro t ht
  constructor
  · apply (sub_le_sub (hv t ht) (le_refl (returnAt M H (π (f t)) (hc (f t)).1 0 s))).trans
    rw [mode_signed b M s H d q π (f t) (hc (f t)) hr]
    exact Finset.sum_le_sum (fun h _ => le_abs_self (E h (f t) (f t)))
  · intro X W hX
    exact Finset.sum_congr rfl fun h hh =>
      congrArg abs (hX h (Finset.mem_range.mp hh) (f t) (f t))

end BanditRLProof.RL.BellmanRank
