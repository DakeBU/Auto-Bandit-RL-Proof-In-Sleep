import BanditRLProof.OnlineEnsembleComparison
import BanditRLProof.OnlineEnsembleRate
import BanditRLProof.OnlineSubgradientDescent
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-91.
Construct the doubling balls, recover the initial distribution and keep every weight positive.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

def doublingBall (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (hR : 0 < R) (i : ℕ) : Domain E :=
  ⟨Metric.closedBall 0 (gridRadius R i),
    ⟨0, Metric.mem_closedBall_self (mul_nonneg hR.le (pow_nonneg (by norm_num) i))⟩,
    Metric.isClosed_closedBall, convex_closedBall _ _⟩

def doublingRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (R : ℝ) (hR : 0 < R) (L : ℝ≥0) (η : Fin (n + 1) → ℝ) (α : ℝ)
    (f : ℕ → E → EReal) (p : ℕ → Fin (n + 1) → ℝ) (y : ℕ → Fin (n + 1) → E)
    (g : ℕ → E) (T : ℕ) : Prop :=
  ensembleRun (fun i => doublingBall E R hR i.val) η
    (fun i : Fin (n + 1) => (L : ℝ) * gridRadius R i.val) 0 α f p y g T

theorem doubling_min (n : ℕ) {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L) :
    let c := (fun i : Fin (n + 1) => (L : ℝ) * gridRadius R i.val)
    (∀ i, 0 < c i) ∧ ∀ i, c 0 ≤ c i := by
  let c := fun i : Fin (n+1) => (L:ℝ) * gridRadius R i.val
  have hl := NNReal.coe_pos.mpr hL
  have hu (i : Fin (n+1)) : R ≤ gridRadius R i.val := by
    simpa [gridRadius] using mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i.val)) hR.le
  change (∀ i, 0 < c i) ∧ ∀ i, c 0 ≤ c i
  refine ⟨fun i => mul_pos hl (hR.trans_le (hu i)),?_⟩
  intro i
  apply mul_le_mul_of_nonneg_left _ hl.le
  simpa [gridRadius] using hu i

theorem doubling_start {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    {η : Fin (n + 1) → ℝ} {α : ℝ} {f : ℕ → E → EReal}
    {p : ℕ → Fin (n + 1) → ℝ} {y : ℕ → Fin (n + 1) → E} {g : ℕ → E}
    (run : doublingRun R hR L η α f p y g T) :
    let c := (fun i : Fin (n + 1) => (L : ℝ) * gridRadius R i.val)
    (∀ i, i ≠ 0 → p 0 i = c 0 / c i * (c i / (∑ k, c k))) ∧
      p 0 0 = 1 - ∑ i ∈ univ.erase 0, p 0 i := by
  obtain ⟨hc,hm⟩ := doubling_min n hR hL
  rw [run.2.1]
  exact scale_seed_prior 0 hc hm

theorem doubling_probability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    {η : Fin (n + 1) → ℝ} {α : ℝ} {f : ℕ → E → EReal}
    {p : ℕ → Fin (n + 1) → ℝ} {y : ℕ → Fin (n + 1) → E} {g : ℕ → E}
    (run : doublingRun R hR L η α f p y g T)
    (t : ℕ) (ht : t ≤ T) :
    p t ∈ nonnegativeMassSimplex (n+1) 1 ∧ ∀ i, 0 < p t i := by
  obtain ⟨hc,hm⟩ := doubling_min n hR hL
  exact ensemble_probability run hc hm t ht

end BanditRL.OnlineEnsemble
