import BanditRLProof.OnlineFairSign
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace Tests.OnlineFairSignCanary

open BanditRL.OnlineBetting

def fair : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance fair_prob : IsProbabilityMeasure fair := by unfold fair; infer_instance

def law : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fair)
instance law_prob : IsProbabilityMeasure law := by unfold law; infer_instance

def toss (t : ℕ) (ω : ℕ → Bool) : Bool := ω t

theorem half : fair.real {true} = 1/2 := by
  rw [Measure.real, fair, PMF.toMeasure_apply_singleton _ true (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num

theorem measurable_toss (i : ℕ) : Measurable (toss i) := measurable_pi_apply i

theorem fairness (i : ℕ) : law.real {ω | toss i ω = true} = 1/2 := by
  have h : law.map (toss i) = fair := Measure.infinitePi_map_eval (fun _ : ℕ => fair) i
  have h1 := half
  rw [← h, Measure.real, Measure.map_apply (measurable_toss i) (measurableSet_singleton _)] at h1
  exact h1

theorem full_past (i : ℕ) : Indep (MeasurableSpace.comap (toss i) inferInstance)
    (MeasurableSpace.comap (past toss i) inferInstance) law := by
  have hi : iIndepFun toss law :=
    iIndepFun_infinitePi (X := fun _ : ℕ => (id : Bool → Bool))
      (P := fun _ : ℕ => fair) (fun _ => measurable_id)
  have h := hi.indepFun_finset {i} (range i) (by simp) measurable_toss
  let left : (↥({i} : Finset ℕ) → Bool) → Bool := fun v => v ⟨i, by simp⟩
  let right : (↥(range i) → Bool) → (Fin i → Bool) :=
    fun v j => v ⟨j.val, mem_range.mpr j.isLt⟩
  exact h.comp (show Measurable left from Measurable.of_discrete)
    (show Measurable right from Measurable.of_discrete)

theorem empty_history (ω ω' : ℕ → Bool) : past toss 0 ω = past toss 0 ω' := by
  funext j
  exact Fin.elim0 j

end Tests.OnlineFairSignCanary
