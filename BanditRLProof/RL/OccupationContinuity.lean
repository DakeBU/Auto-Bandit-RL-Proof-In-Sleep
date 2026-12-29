import BanditRLProof.RL.PolicyIncrement

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–113.
Continuity of the probability entries implies continuity of the objective and of each normalized pair and state mass. Finiteness keeps the new state weights bounded.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem objective_continuous {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [TopologicalSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hc : ∀ s a, ContinuousAt (fun u => (π u s).real {a}) θ)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) :
    ContinuousAt (fun u => primalCost μ (stateValue P (π u) r γ)) θ := by
  let R := fun (x : S × A) u => ((π u x.1).real {x.2} - (π θ x.1).real {x.2}) *
    actionValue P (π θ) r γ x
  let d := fun (x : S × A) u => visits (planMass P γ μ (π u)) x.1
  have hi (x : S × A) : Tendsto (R x) (𝓝 θ) (𝓝 0) := by
    have h := ((hc x.1 x.2).tendsto.sub (tendsto_const_nhds (x := (π θ x.1).real {x.2}))).mul
      (tendsto_const_nhds (x := actionValue P (π θ) r γ x))
    simpa only [sub_self, zero_mul] using h
  have hd (x : S × A) : Tendsto (fun u => d x u * R x u) (𝓝 θ) (𝓝 0) := by
    have hb : IsBoundedUnder (· ≤ ·) (𝓝 θ) (fun u => ‖d x u‖) := by
      refine ⟨1, eventually_map.mpr (Eventually.of_forall fun u => ?_)⟩
      have h := visit_interval P (π u) μ γ hγ hlt x.1
      change ‖visits (planMass P γ μ (π u)) x.1‖ ≤ 1
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    simpa only [mul_comm] using (hi x).zero_mul_isBoundedUnder_le (g := d x) hb
  have h := (tendsto_finset_sum univ fun x _ => hd x).div_const (1-γ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [fun u => policy_increment P (π θ) μ γ hγ hlt r hr (π u)]
  simpa only [sum_const_zero, zero_div, norm_zero] using h.norm

theorem masses_continuous {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [TopologicalSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hc : ∀ s a, ContinuousAt (fun u => (π u s).real {a}) θ) (x : S × A) :
    ContinuousAt (fun u => planMass P γ μ (π u) x) θ := by
  let b := ({x} : Set (S × A)).indicator (1 : S × A → ℝ)
  have eq (u) : planMass P γ μ (π u) x = (1-γ) * primalCost μ (stateValue P (π u) b γ) := by
    simp only [planMass, startMass, primalCost, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [eq]
  exact continuousAt_const.mul (objective_continuous P μ γ hγ hlt π θ hc b (eventPay_bounds {x}))

theorem visits_continuous {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [TopologicalSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hc : ∀ s a, ContinuousAt (fun u => (π u s).real {a}) θ) (s : S) :
    ContinuousAt (fun u => visits (planMass P γ μ (π u)) s) θ := by
  unfold visits
  apply tendsto_finset_sum
  exact fun a _ => (masses_continuous P μ γ hγ hlt π θ hc (s,a)).tendsto

end BanditRLProof.PolicyGradient
