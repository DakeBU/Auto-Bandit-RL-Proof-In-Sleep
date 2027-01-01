import BanditRLProof.OnlineFairSign
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 26–27, PDF pp. 38–39.
An arbitrary stake on the previous Boolean history is measurable with finite range at each time. Pull it outside the conditional expectation.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace BanditRL.OnlineBetting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def netStep (c : ℕ → Ω → Bool) (x : (t : ℕ) → (Fin t → Bool) → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  x t (past c t ω) * signedOutcome (c t ω)

theorem predictable_net_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i))
    (F : Filtration ℕ mΩ)
    (hp : ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance)
    (hfair : ∀ i, μ.real {ω | c i ω = true} = 1/2)
    (hind : ∀ i, Indep (MeasurableSpace.comap (c i) inferInstance) (F i) μ)
    (x : (i : ℕ) → (Fin i → Bool) → ℝ) (t : ℕ) :
    Measurable[F t] (fun ω => x t (past c t ω)) ∧
    Measurable[F (t + 1)] (netStep c x t) ∧ Integrable (netStep c x t) μ ∧
    μ[netStep c x t | F t] =ᵐ[μ] (fun _ => 0) := by
  let X := fun ω => x t (past c t ω)
  let Y := fun ω => signedOutcome (c t ω)
  have read (i : ℕ) : Measurable[F i] (past c i) := Measurable.of_comap_le (hp i).ge
  have hx : Measurable[F t] X := (Measurable.of_discrete (f := x t)).comp (read t)
  have hs : Measurable signedOutcome := Measurable.of_discrete
  have hy : Measurable[F (t + 1)] Y := hs.comp
    ((measurable_pi_apply (Fin.last t)).comp (read (t + 1)))
  have hnext : Measurable[F (t + 1)] (netStep c x t) :=
    (hx.mono (F.mono (Nat.le_succ _)) le_rfl).mul hy
  obtain ⟨M, hM⟩ := (Set.finite_range (fun u => ‖x t u‖)).bddAbove
  have hi : Integrable (X * Y) μ := by
    refine Integrable.of_bound ((hnext.mono (F.le _) le_rfl).aestronglyMeasurable) M ?_
    apply Filter.Eventually.of_forall
    intro ω
    have hn : ‖signedOutcome (c t ω)‖ = 1 := by cases c t ω <;> simp [signedOutcome]
    change ‖x t (past c t ω) * signedOutcome (c t ω)‖ ≤ M
    rw [norm_mul, hn, mul_one]
    exact hM (Set.mem_range_self (past c t ω))
  refine ⟨hx, hnext, hi, ?_⟩
  obtain ⟨hyint, hzero⟩ := fair_signed_mean μ _ (hc t) (hfair t)
  have hyc : Measurable[MeasurableSpace.comap (c t) inferInstance] (c t) :=
    Measurable.of_comap_le le_rfl
  have he := condExp_indep_eq (measurable_iff_comap_le.mp (hc t)) (F.le t)
    (hs.comp hyc).stronglyMeasurable (hind t)
  refine (condExp_mul_of_stronglyMeasurable_left hx.stronglyMeasurable hi hyint).trans ?_
  filter_upwards [he] with ω h
  change μ[Y | F t] ω = ∫ a, signedOutcome (c t a) ∂μ at h
  change X ω * μ[Y | F t] ω = 0
  rw [h, hzero, mul_zero]

end BanditRL.OnlineBetting
