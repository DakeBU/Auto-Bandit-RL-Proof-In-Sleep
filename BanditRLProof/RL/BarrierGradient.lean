import BanditRLProof.RL.BarrierObjective

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–124.
Differentiate the full log sum on a coordinate line. For any differentiable base objective, identify the table pairing and the derivative correction.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem row_log_sum {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (s : S) (a : A) :
    HasDerivAt (fun t : ℝ => ∑ u, ∑ b,
      Real.log (softmaxProbability ((θ + t • logitUnit s a) u) b))
      (1 - (Fintype.card A : ℝ) * softmaxProbability (θ s) a) 0 := by
  let f := fun (u : S) (b : A) (t : ℝ) =>
    Real.log (softmaxProbability ((θ + t • logitUnit s a) u) b)
  let g := fun (u : S) (b : A) =>
    if u = s then (if b = a then (1 : ℝ) else 0) - softmaxProbability (θ u) a else 0
  have h : HasDerivAt (fun t : ℝ => ∑ u, ∑ b, f u b t) (∑ u, ∑ b, g u b) 0 :=
    HasDerivAt.fun_sum (A := fun u t => ∑ b, f u b t) (A' := fun u => ∑ b, g u b)
      fun u _ => HasDerivAt.fun_sum (A := f u) (A' := g u)
        (fun b _ => logit_log_derivative θ s a u b)
  have he : (∑ u, ∑ b, g u b) = 1 - (Fintype.card A : ℝ) * softmaxProbability (θ s) a := by
    rw [Finset.sum_eq_single s]
    · simp [g,Finset.sum_sub_distrib]
    · intro u _ hu
      simp [g,hu]
    · simp
  rw [he] at h
  exact h

theorem barrier_pairing {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (κ : ℝ) (θ : S → A → ℝ) (hd : DifferentiableAt ℝ J θ) :
    ∃ L : (S → A → ℝ) →L[ℝ] ℝ, HasFDerivAt (barrierObjective J κ) L θ ∧
      ∀ v, L v = ∑ s, ∑ a, tableGradient (barrierObjective J κ) θ s a * v s a := by
  have h : DifferentiableAt ℝ (barrierObjective J κ) θ := by
    apply DifferentiableAt.add _ (differentiableAt_const _)
    refine hd.add (DifferentiableAt.const_mul ?_ _)
    refine DifferentiableAt.fun_sum (A := fun u (z : S → A → ℝ) =>
      ∑ b, Real.log (softmaxProbability (z u) b)) ?_
    intro u _
    refine DifferentiableAt.fun_sum (A := fun b (z : S → A → ℝ) =>
      Real.log (softmaxProbability (z u) b)) ?_
    intro b _
    have he := differentiable_pi.mp (differentiable_pi.mp
      (tabular_policy (S := S) (A := A)) u) b
    exact (he θ).log (softmaxProbability_pos _ _).ne'
  exact ⟨_,h.hasFDerivAt,table_pairing _ _ _ h.hasFDerivAt⟩

theorem barrier_gradient {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (κ : ℝ) (θ : S → A → ℝ) (hd : DifferentiableAt ℝ J θ) (s : S) (a : A) :
    tableGradient (barrierObjective J κ) θ s a =
      tableGradient J θ s a + κ / (Fintype.card S : ℝ) * (1 / (Fintype.card A : ℝ) - softmaxProbability (θ s) a) := by
  have hm : 0 < (Fintype.card A : ℝ) := by positivity
  let z := fun t : ℝ => θ + t • logitUnit s a
  have he : DifferentiableAt ℝ J (z 0) := by simpa [z] using hd
  have hz : DifferentiableAt ℝ z 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const (logitUnit s a)).const_add θ).differentiableAt
  have hJ := (he.comp 0 hz).hasDerivAt
  have h := (hJ.add ((row_log_sum θ s a).const_mul
    (κ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ))))).add_const
      (κ * Real.log (Fintype.card A : ℝ))
  unfold tableGradient
  refine h.deriv.trans ?_
  simp only [Function.comp_def,z]
  have hn : 0 < (Fintype.card S : ℝ) := by positivity
  field_simp

end BanditRLProof.PolicyGradient
