import BanditRLProof.RL.RealizedFeasibility
import BanditRLProof.RL.OptimisticSelection
import BanditRLProof.RL.RealizedResidual

/-!
Agarwal et al., June 27, 2026. Lemma 8.15, p. 105. The realized candidate survives for
either sampling convention. An attained maximum then gives optimism.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Population error at a fixed start. True uses the V action and false the Q action. -/
def modeError {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (useV : Bool) (M : Model S A) (s : S) (H : ℕ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (h : ℕ) (f g : G) : ℝ :=
  if useV then vError M (Measure.dirac s) H h (π f) (π g) (q g)
  else qError M (Measure.dirac s) H h (π f) (q g)

theorem mode_zero {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (useV : Bool) (M : Model S A) (s : S) {H : ℕ}
    {q : G → ℕ → S × A → ℝ} {π : G → ℕ → S → A} {z : G}
    (hc : consistent H (q z) (π z)) (hz : realizes M H (q z)) (h : ℕ) (hh : h < H)
    (f : G) : modeError useV M s H q π h f z = 0 := by
  obtain ⟨_,hv,hq⟩ := realized_errors M (Measure.dirac s) H h hh (π f) (π z) (q z) hc hz
  cases useV
  · exact hq
  · exact hv

theorem optimistic_value :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (useV : Bool) (M : Model S A) (s : S) (H T : ℕ) (ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (f : ℕ → G)
    (e : ℕ → ℕ → G → ℝ) (z : G),
    0 < H → (∀ g, consistent H (q g) (π g)) → realizes M H (q z) →
    accurate H T ε e (modeError useV M s H q π) f →
    let u := fun g => predicted H (q g) 0 s
    let R := Real.sqrt T * ε
    (∀ t ≤ T, z ∈ survivors H R e t) ∧
    ((∀ t < T, optimistic H R u e t (f t)) →
      ∀ t < T, envelope (atStage M H 0) s ≤ u (f t)) := by
  intro G S A _ _ _ useV M s H T ε q π f e z hH hc hz ha u R
  have hf := realized_feasible H T ε e _ f z ha
    (mode_zero useV M s (q := q) (π := π) (z := z) (hc z) hz)
  refine ⟨hf,?_⟩
  intro ho t ht
  have hu : u z = envelope (atStage M H 0) s :=
    congrFun ((realized_greedy M H hH (q z) (π z) (hc z) hz).1 0 (Nat.zero_le _)) s
  exact hu.symm.trans_le ((ho t ht).2 z (hf t ht.le))

end BanditRLProof.RL.BellmanRank
