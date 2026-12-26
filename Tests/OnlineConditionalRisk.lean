import BanditRLProof.OnlineConditionalRisk
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineConditionalRiskCanary

open BanditRL.OnlineRisk

def fair : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance fair_prob : IsProbabilityMeasure fair := by unfold fair; infer_instance

def law : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fair)
instance law_prob : IsProbabilityMeasure law := by unfold law; infer_instance

def toss (t : ℕ) (ω : ℕ → Bool) : Bool := ω t
def loss (v z : Bool) : ℝ := if v then 1 else if z then 1 else 0
def adaptive (t : ℕ) (ω : ℕ → Bool) : Bool := if t = 0 then false else ω 0
def fixed (u : Bool) (_ : ℕ) (_ : ℕ → Bool) : Bool := u

theorem toss_measure (i : ℕ) : Measurable (toss i) := measurable_pi_apply i

theorem toss_law (i : ℕ) : law.map (toss i) = fair :=
  Measure.infinitePi_map_eval (fun _ : ℕ => fair) i

theorem iid (T : ℕ) : iIndepFun (fun i : Fin T => toss i.val) law := by
  have h : iIndepFun toss law :=
    iIndepFun_infinitePi (X := fun _ : ℕ => (id : Bool → Bool))
      (P := fun _ : ℕ => fair) (fun _ => measurable_id)
  exact h.precomp (g := fun i : Fin T => i.val) Fin.val_injective

theorem unit_range (v z : Bool) : loss v z ∈ Set.Icc (0 : ℝ) 1 := by
  cases v <;> cases z <;> norm_num [loss]

theorem two_means (v : Bool) : population fair loss v = if v then 1 else 1/2 := by
  rw [population, fair, PMF.integral_eq_sum]
  cases v <;> norm_num [loss, PMF.uniformOfFintype_apply, Fintype.sum_bool, ENNReal.toReal_inv]

theorem prediction_from_past (t : ℕ) :
    ∃ a : (Fin t → Bool) → Bool, Measurable a ∧
      ∀ ω, adaptive t ω = a (observationPast toss t ω) := by
  by_cases h : t = 0
  · exact ⟨fun _ => false, measurable_const, fun ω => by simp [adaptive, h]⟩
  · let i : Fin t := ⟨0, Nat.pos_of_ne_zero h⟩
    exact ⟨fun w => w i, measurable_pi_apply i,
      fun ω => by simp [adaptive, h, observationPast, i, toss]⟩

theorem cannot_read_current :
    ¬ ∃ a : (Fin 0 → Bool) → Bool, ∀ ω, ω 0 = a (observationPast toss 0 ω) := by
  rintro ⟨a, ha⟩
  have same : observationPast toss 0 (fun _ => false) = observationPast toss 0 (fun _ => true) :=
    funext fun i => Fin.elim0 i
  have ne : false = true := (ha _).trans ((congrArg a same).trans (ha _).symm)
  contradiction

end Tests.OnlineConditionalRiskCanary
