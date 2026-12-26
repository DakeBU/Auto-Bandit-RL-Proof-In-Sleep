import BanditRLProof.OnlineAgnosticPAC

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 3.16 and an application of Theorem 3.17, printed pp. 29–32, PDF pp. 41–44.
Select an empirical minimizer by applying the shared measurable finite maximizer to negative risks. Prove measurability of the success event.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

def empiricalWinner {D V : Type*} [Fintype V] [Nonempty V]
    (f : V → D → ℝ) (T : ℕ) (z : Fin T → D) : V :=
  BanditRLProof.FiniteRealArgmax.choose (fun x => -sampleRisk f z x)

theorem empirical_minimum {D V : Type*} [Fintype V] [Nonempty V]
    (f : V → D → ℝ) (T : ℕ) (z : Fin T → D) (x : V) :
    sampleRisk f z (empiricalWinner f T z) ≤ sampleRisk f z x := by
  exact neg_le_neg_iff.mp
    (BanditRLProof.FiniteRealArgmax.score_le_choose (fun v => -sampleRisk f z v) x)

theorem measurable_winner {D V : Type*} [MeasurableSpace D] [Fintype V] [Nonempty V] [MeasurableSpace V]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (T : ℕ) :
    Measurable (empiricalWinner f T) := by
  apply BanditRLProof.FiniteRealArgmax.measurable_choose_of_forall_measurable
    (fun z : Fin T → D => fun x => -sampleRisk f z x)
  intro x
  unfold sampleRisk empirical
  exact ((Finset.measurable_fun_sum _ fun i _ =>
    (hf x).comp (measurable_pi_apply i)).div_const _).neg

theorem measurable_error {D V : Type*} [MeasurableSpace D] [Fintype V] [Nonempty V]
    (ρ : Measure D) (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (T : ℕ) (ε : ℝ) :
    MeasurableSet {z | excessRisk ρ f (empiricalWinner f T z) ≤ ε} := by
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have h := BanditRLProof.FiniteRealArgmax.measurable_selected_score_of_forall_measurable
    (fun (_ : Fin T → D) => population ρ f) (fun _ => measurable_const)
    (empiricalWinner f T) (measurable_winner f hf T)
  exact measurableSet_le (h.sub measurable_const) measurable_const

end BanditRL.OnlineRisk
