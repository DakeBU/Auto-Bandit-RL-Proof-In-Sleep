import BanditRLProof.OnlineRiskConversion
import BanditRLProof.OnlineEmpiricalLaw
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
Use the existing empirical average on the observed sample. Every minimizer transfers to the population objective under a uniform two-sided error bound.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

def sampleRisk {D V : Type*} (f : V → D → ℝ) {T : ℕ} (z : Fin T → D) (x : V) : ℝ :=
  empirical (fun v i => f v (z i)) x

theorem risk_under_data {D V : Type*} [MeasurableSpace D] (f : V → D → ℝ)
    (hf : ∀ x, Measurable (f x)) {T : ℕ} [NeZero T] (z : Fin T → D) (x : V) :
    population (dataLaw z) f x = sampleRisk f z x := by
  exact (data_integral z (f x) (hf x)).2

theorem sample_measurable {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x))
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t)) (x : V) :
    Measurable (fun ω => sampleRisk f (observationPast Z T ω) x) := by
  unfold sampleRisk empirical observationPast
  exact (Finset.measurable_fun_sum _ fun i _ => (hf x).comp (hz i.val i.isLt)).div_const _

theorem minimizer_transfer {V : Type*} (S : Finset V) (sne : S.Nonempty) (r a : V → ℝ) (q : ℝ)
    (hd : ∀ x ∈ S, |r x - a x| ≤ q) :
    (∃ y ∈ S, ∀ x ∈ S, a y ≤ a x) ∧
      ∀ y ∈ S, (∀ x ∈ S, a y ≤ a x) → r y ≤ S.inf' sne r + 2 * q := by
  refine ⟨S.exists_min_image a sne, ?_⟩
  intro y hy hmin
  obtain ⟨v, hv, eq⟩ := S.exists_mem_eq_inf' sne r
  rw [eq]
  linarith [(abs_le.mp (hd y hy)).2, (abs_le.mp (hd v hv)).1, hmin v hv]

end BanditRL.OnlineRisk
