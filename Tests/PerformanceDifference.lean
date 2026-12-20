import BanditRLProof.RL.PerformanceDifference
import Tests.PlanningValue

open MeasureTheory ProbabilityTheory Finset BanditRLProof.DiscountedRL Tests.SweepCanary
noncomputable section
namespace Tests.DifferenceCanary

theorem policy_gap :
    let π := Kernel.deterministic bad (measurable_of_countable bad)
    let μ := Measure.dirac ()
    primalCost μ (stateValue loop π r (1/2)) - primalCost μ (historyV loop delayed r (1/2)) = -1 ∧
    (∑ x, planMass loop (1/2) μ π x * initialAdv loop r (1/2) delayed x)/(1-1/2) = 0 ∧
    ¬generalBaseline loop r (1/2) μ π := by
  intro π μ
  have hk (x) : loop x = Measure.dirac () := by rw [loop, Kernel.deterministic_apply]
  obtain ⟨hv,hd,_,hs,hfail⟩ := contrast_results loop r hk (fun _ => rfl)
  change stateValue loop π r (1/2) () = 0 at hv
  change (∑ x, planMass loop (1/2) μ π x * initialAdv loop r (1/2) delayed x) = 0 at hs
  refine ⟨?_,?_,hfail⟩
  · rw [primalCost, primalCost, Fintype.sum_unique, Fintype.sum_unique]
    change μ.real {()} * stateValue loop π r (1/2) () -
      μ.real {()} * historyV loop delayed r (1/2) () = -1
    rw [hv,hd,Measure.real,show μ = Measure.dirac () from rfl,
      Measure.dirac_apply' _ (MeasurableSet.singleton ())]
    simp
  · rw [hs,zero_div]

theorem switch :
    let π := Kernel.deterministic bad (measurable_of_countable bad)
    let ρ := Kernel.deterministic (fun _ : Unit => true) measurable_const
    let μ := Measure.dirac ()
    (∑ x, planMass loop (1/2) μ π x * advantage loop r (1/2) ρ x)/(1-1/2) = -2 := by
  intro π ρ μ
  have hk (x) : loop x = Measure.dirac () := by rw [loop, Kernel.deterministic_apply]
  have hr (x) : r x ∈ Set.Icc 0 1 := by unfold r; split <;> simp
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  have h0 : stateValue loop π r (1/2) () = 0 := (contrast_results loop r hk (fun _ => rfl)).1
  have h2 : stateValue loop ρ r (1/2) () = 2 := by
    obtain ⟨hv,hq⟩ := stationary_consistency loop ρ hr hγ hlt
    have he := hv ()
    have hf := hq ((),true)
    rw [hk,integral_dirac,show r ((),true) = 1 from rfl] at hf
    dsimp only [ρ] at he hf ⊢
    rw [Kernel.deterministic_apply,integral_dirac] at he
    linarith
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  rw [← stationary_difference loop r (1/2) μ π hr hγ hlt ρ,primalCost,primalCost,
    Fintype.sum_unique,Fintype.sum_unique]
  change μ.real {()} * stateValue loop π r (1/2) () - μ.real {()} * stateValue loop ρ r (1/2) () = -2
  rw [h0,h2,Measure.real,show μ = Measure.dirac () from rfl,
    Measure.dirac_apply' _ (MeasurableSet.singleton ())]
  norm_num

end Tests.DifferenceCanary
end

open MeasureTheory ProbabilityTheory Finset BanditRLProof.DiscountedRL Tests.SweepCanary
noncomputable section
namespace Tests.SignedCanary

theorem negative :
    let π := Kernel.deterministic bad (measurable_of_countable bad)
    let μ := Measure.dirac ()
    let f := fun x => 7 * r x - 3
    f ((),true) = 4 ∧ f ((),false) = -3 ∧
    primalCost μ (stateValue loop π f (1/2)) = -6 := by
  intro π μ f
  have hk (x) : loop x = Measure.dirac () := by rw [loop, Kernel.deterministic_apply]
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hz : (∑ x, planMass loop (1/2) μ π x * initialAdv loop r (1/2) delayed x) = 0 :=
    (contrast_results loop r hk (fun _ => rfl)).2.2.2.1
  have ha (x) : initialAdv loop r (1/2) delayed x = r x := by
    rw [initialAdv, delayed_pair loop r hk (fun _ => rfl),show x.1 = () from rfl,
      delayed_value loop r hk (fun _ => rfl)]
    ring
  simp_rw [ha] at hz
  have hu := (average_flow loop π hγ hlt μ).2.1
  refine ⟨by norm_num [f,r],by norm_num [f,r],?_⟩
  have he := signed_results loop π hγ hlt μ f
  rw [he]
  have heq (x) : planMass loop (1/2) μ π x * f x =
      7 * (planMass loop (1/2) μ π x * r x) - 3 * planMass loop (1/2) μ π x := by
    unfold f
    ring
  simp_rw [heq,sum_sub_distrib,← mul_sum,hz,hu]
  norm_num

end Tests.SignedCanary
end

open MeasureTheory ProbabilityTheory Finset BanditRLProof.DiscountedRL Tests.SweepCanary
noncomputable section
namespace Tests.ReuseProbe
def π := Kernel.deterministic bad (measurable_of_countable bad)
instance : IsMarkovKernel π := by unfold π; infer_instance
def μ := Measure.dirac ()
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
def f (x : Unit × Bool) := 7 * r x - 3

theorem signed_case : primalCost μ (stateValue loop π f (1/2)) =
    (∑ x, planMass loop (1/2) μ π x * f x)/(1-1/2) := by
  exact signed_results loop π (by norm_num) (by norm_num) μ f

theorem impossible_range : ¬ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) := by
  intro h
  have hh := h ((), false)
  norm_num [f,r] at hh

theorem delay_refuted : ¬ (primalCost μ (stateValue loop π r (1/2)) -
    primalCost μ (historyV loop delayed r (1/2)) =
    (∑ x, planMass loop (1/2) μ π x * initialAdv loop r (1/2) delayed x)/(1-1/2)) := by
  have h : primalCost μ (stateValue loop π r (1/2)) -
      primalCost μ (historyV loop delayed r (1/2)) = -1 := DifferenceCanary.policy_gap.1
  have k : (∑ x, planMass loop (1/2) μ π x * initialAdv loop r (1/2) delayed x)/(1-1/2) = 0 :=
    DifferenceCanary.policy_gap.2.1
  rw [h,k]
  norm_num

theorem reset_changes_target :
    π () = (delayed [] ()).1 ∧
    primalCost μ (stateValue loop π r (1/2)) - primalCost μ (stateValue loop π r (1/2)) = 0 ∧
    primalCost μ (stateValue loop π r (1/2)) - primalCost μ (historyV loop delayed r (1/2)) = -1 := by
  refine ⟨?_,sub_self _,DifferenceCanary.policy_gap.1⟩
  rw [π, Kernel.deterministic_apply]
  rfl

end Tests.ReuseProbe
end
