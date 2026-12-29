import BanditRLProof.RL.VisitLower

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Differentiate a row log probability along a single table coordinate. Identify the result with the existing continuous score evaluated on this direction.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def logitUnit {S A : Type*} [DecidableEq S] [DecidableEq A] (s : S) (a : A) : S → A → ℝ :=
  fun u b => if u = s then (if b = a then 1 else 0) else 0

theorem logit_log_derivative {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (s : S) (a : A) (u : S) (b : A) :
    HasDerivAt (fun t : ℝ =>
      Real.log (softmaxProbability ((θ + t • logitUnit s a) u) b))
      (if u = s then (if b = a then 1 else 0) - softmaxProbability (θ u) a else 0) 0 := by
  let z := fun t : ℝ => (θ + t • logitUnit s a) u
  have he (c : A) : HasDerivAt (fun t : ℝ => z t c) (logitUnit s a u c) 0 := by
    simpa only [one_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (logitUnit s a u c)).const_add (θ u c)
  have h := log_derivative z (logitUnit s a u) 0 he b
  have h0 : z 0 = θ u := by simp [z]
  rw [h0] at h
  by_cases hu : u = s
  · simpa [logitUnit,hu,z] using h
  · simpa [logitUnit,hu,z] using h

theorem logit_entry {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    (θ : S → A → ℝ) (x : S × A) :
    HasFDerivAt (fun z => (softmaxTable z x.1).real {x.2})
      (fderiv ℝ (fun z => (softmaxTable z x.1).real {x.2}) θ) θ := by
  simp only [softmax_table_mass]
  have h : Differentiable ℝ (fun z : S → A → ℝ => softmaxProbability (z x.1)) :=
    differentiable_pi.mp (tabular_policy (S := S) (A := A)) x.1
  have he : Differentiable ℝ (fun z : S → A → ℝ => softmaxProbability (z x.1) x.2) :=
    differentiable_pi.mp h x.2
  exact (he θ).hasFDerivAt

theorem logit_score {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (s : S) (a : A) (u : S) (b : A) :
    supportedScore softmaxTable θ (u,b) (logitUnit s a) =
      if u = s then (if b = a then 1 else 0) - softmaxProbability (θ u) a else 0 := by
  letI : ∀ z : S → A → ℝ, IsMarkovKernel (softmaxTable z) := softmax_table_markov
  have hp : 0 < (softmaxTable θ u).real {b} := by
    rw [softmax_table_mass]
    exact softmaxProbability_pos _ _
  have hd := (score_on_support softmaxTable θ (u,b) _ (logit_entry θ (u,b)) hp).1
  let l := fun t : ℝ => θ + t • logitUnit s a
  have hl : HasDerivAt l (logitUnit s a) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (logitUnit s a)).const_add θ
  have h0 : l 0 = θ := by simp [l]
  have hh : HasFDerivAt (fun z => Real.log ((softmaxTable z u).real {b}))
      (supportedScore softmaxTable θ (u,b)) (l 0) := h0.symm ▸ hd
  have h := hh.comp_hasDerivAt 0 hl
  simp only [Function.comp_def,softmax_table_mass] at h
  exact h.unique (logit_log_derivative θ s a u b)

end BanditRLProof.PolicyGradient
