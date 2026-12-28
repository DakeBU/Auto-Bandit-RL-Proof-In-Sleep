import BanditRLProof.RL.ScalarTrial

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Separate a fixed prior envelope from the experiment and prove that every compatible risk lies below it.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def budgetCurve (a : ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  2*((k:ℝ)/10000+1)+2*k*errorCharge k |m*a|

theorem budget_integrable (π : Measure ℝ) [IsProbabilityMeasure π] (a : ℝ) (k : ℕ) :
    Integrable (budgetCurve a k) π := by
  have hm : Measurable (fun m : ℝ => errorCharge k |m*a|) := by
    unfold errorCharge
    fun_prop
  have hi : Integrable (fun m : ℝ => errorCharge k |m*a|) π :=
    (integrable_const (10000:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => charge_uniform k _ (abs_nonneg _))
  exact (integrable_const _).add (hi.const_mul (2*(k:ℝ)))

theorem budget_limit (π : Measure ℝ) [IsProbabilityMeasure π] (a : ℝ) :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧
      (∫ m, budgetCurve a k m ∂π) < Real.sqrt ((k:ℝ)^2)/2500 := by
  exact below_square_target π (fun m => |m*a|) (by fun_prop) (fun _ => abs_nonneg _)
    (budgetCurve a) (budget_integrable π a)
    (fun _ _ => Eventually.of_forall fun _ => le_rfl)

theorem risk_le_budget {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    [IsMarkovKernel K] (D : Set ℝ) (m a l h : ℝ)
    (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D)
    (he : ∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h)
    (valid : ∀ z ∈ D, |m*z| ≤ 1) (k : ℕ) (hk : 16 ≤ k)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (law : compatibleLaw K a l h ((k:ℝ)/10000) r (k^2) m) :
    scalarRisk K a l h ((k:ℝ)/10000) r (k^2) m ≤ budgetCurve a k m := by
  obtain ⟨hy,_⟩ := best_end_optimal D l h m hl hh (fun z hz => (he z hz).2)
  have hb : 0 < (k:ℝ)/10000 := by
    have : 0 < k := by omega
    positivity
  obtain ⟨hy',hyl,hyh⟩ := he _ hy
  exact square_conversion k |m*a| _ (history_cost (K m) m a l h (bestEnd l h m)
    _ _ hyl hyh hy' (he l hl).1 (he h hh).1 hb (valid a ha) r hr
    (fun i hi => (law i hi).1) (fun i hi => (law i hi).2))

end BanditRLProof.RL.FixedPrior
