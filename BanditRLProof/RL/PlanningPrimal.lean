import BanditRLProof.RL.PlanningImprovement

/-!
The primal LP in Section 1.3.4, printed p. 16. The optimum over history policies
is the least feasible vector. Full support makes its objective uniquely minimal.
The order argument works for real inputs and gives no solver runtime bound.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) (r : S × A → ℝ) (γ : ℝ)

def primalFeasible (v : S → ℝ) : Prop :=
  ∀ s a, r (s,a) + γ * (∫ t, v t ∂P (s,a)) ≤ v s

variable [IsMarkovKernel P] [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]

def primalCost (μ : Measure S) (v : S → ℝ) : ℝ :=
  ∑ s, μ.real {s} * v s

end

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

theorem primal_least (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    IsLeast {v | primalFeasible P r γ v} (topV P r γ) := by
  obtain ⟨v,u,f,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨_,hv,_⟩ := c.identify hr hγ hlt
  rw [hv]
  constructor
  · intro s a
    exact (c.update (s,a)).trans_le (c.upper s a)
  · intro w hw s
    have h (x : S × A) : u x ≤ r x + γ * ∫ y, u (y,f y) ∂P x := by
      simp only [c.best]
      exact (c.update x).ge
    rw [← c.best s]
    exact policy_order P hγ hlt f u (fun x => w x.1) h (fun x => hw x.1 x.2) (s,f s)

theorem primal_optimum (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsLeast {z | ∃ v, primalFeasible P r γ v ∧ z = primalCost μ v}
      (primalCost μ (topV P r γ)) ∧
    ((∀ s, 0 < μ.real {s}) → ∀ v, primalFeasible P r γ v →
      primalCost μ v = primalCost μ (topV P r γ) → v = topV P r γ) := by
  have h := primal_least P hr hγ hlt
  have mono (v) (hv : primalFeasible P r γ v) (s : S) :
      μ.real {s} * topV P r γ s ≤ μ.real {s} * v s :=
    mul_le_mul_of_nonneg_left (h.2 hv s) measureReal_nonneg
  constructor
  · refine ⟨⟨_,h.1,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact Finset.sum_le_sum fun s _ => mono v hv s
  · intro hs v hv he
    funext s
    refine le_antisymm ?_ (h.2 hv s)
    by_contra! hlt'
    have hu : primalCost μ (topV P r γ) < primalCost μ v :=
      Finset.sum_lt_sum (fun t _ => mono v hv t)
        ⟨s,Finset.mem_univ s,mul_lt_mul_of_pos_left hlt' (hs s)⟩
    exact hu.ne he.symm

end BanditRLProof.DiscountedRL
