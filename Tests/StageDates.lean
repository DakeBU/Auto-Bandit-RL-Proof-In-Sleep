import BanditRLProof.RL.StageDates
import BanditRLProof.RL.TwoRoundNonattainment
open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open BanditRLProof.FiniteHorizonRL.TwoRounds
noncomputable section
namespace Tests.ChronoCanary

def changing : Model Bool Bool where
  P h := Kernel.deterministic (if h = 0 then Prod.snd else Prod.fst) (measurable_of_countable _)
  prob _ := by infer_instance
  r h x := if h = 0 then (if x.2 then 0 else 1/4) else (if x.1 then 1 else 1/2)
  meas _ := measurable_of_countable _
  bounds h x := by split_ifs <;> norm_num

theorem test_dates :
    (∀ x, atStage changing 2 1 x = if x.1 then 1 else 1/2) ∧
    (∀ x, atStage changing 2 0 x = if x.2 then 1 else 3/4) ∧
    (∀ b : Bool, let f := fun h : ℕ => fun _ : Bool => if h = 0 then true else b
                 achieves changing 2 f (fun _ => measurable_of_countable _)) := by
  have step := (switch_seed changing 2).2.1
  have e (x) : atStage changing 2 1 x = if x.1 then 1 else 1/2 := by
    rw [(switch_seed changing 2).2.2 1 (by decide)]
    rfl
  have q (x) : atStage changing 2 0 x = if x.2 then 1 else 3/4 := by
    rw [step 0 (by decide)]
    have hv (s) : envelope (atStage changing 2 1) s = if s then 1 else 1/2 := by
      simp [envelope,e]
    simp only [Nat.zero_add,hv]
    rcases x with ⟨s,a⟩
    cases a <;> norm_num [changing,Kernel.deterministic_apply,integral_dirac]
  refine ⟨e,q,?_⟩
  intro b f
  apply (finite_dates changing 2 (by decide)).2.2
  intro h hh s a
  interval_cases h
  · rw [q,q]
    cases a <;> norm_num [f]
  · simp [e]

def increasing : Model Unit ℕ where
  P _ := Kernel.deterministic (fun _ => ()) measurable_const
  prob _ := by infer_instance
  r _ x := payoff x.2
  meas _ := measurable_of_countable _
  bounds _ x := nonattainment.1 _

theorem no_choice :
    (∀ a, atStage increasing 1 0 ((),a) = payoff a) ∧
    envelope (atStage increasing 1 0) () = 1 ∧ ¬ ∃ f, chooses increasing 1 f := by
  have h (a) : atStage increasing 1 0 ((),a) = payoff a := by
    rw [(switch_seed increasing 1).2.2 0 (by decide)]
    rfl
  refine ⟨h,?_,?_⟩
  · simp only [envelope,h]
    exact nonattainment.2.2.1
  · rintro ⟨f,hf⟩
    have hb := hf 0 (by decide) () (f 0 () + 1)
    rw [h,h] at hb
    exact (nonattainment.2.1 _).not_ge hb

#print axioms test_dates
#print axioms no_choice
end Tests.ChronoCanary
