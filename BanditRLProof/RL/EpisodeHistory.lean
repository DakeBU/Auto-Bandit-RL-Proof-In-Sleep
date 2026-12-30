import BanditRLProof.RL.TabularDecomposition
import BanditRLProof.RL.VisitOptimism

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-75, 78-80.
Specify the information available before an episode and the one-step sampling rule.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def knownBefore {S A : ℕ} {Ω β : Type*} (H k : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A) (f : Ω → β) : Prop :=
  ∀ ω ω', (∀ j < k, ∀ h < H, x ω j h = x ω' j h ∧ a ω j h = a ω' j h ∧
    x ω j (h+1) = x ω' j (h+1)) → (∀ h < H, π ω k h = π ω' k h) → f ω = f ω'

def followsModel {S A : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A) : Prop :=
  ∀ k < K, (∀ ω, x ω k 0 = s₀) ∧ ∀ h < H,
    (∀ ω, a ω k h = π ω k h (x ω k h)) ∧
    ∀ f : Ω → Fin S × Fin A → Fin S → ℝ, knownBefore H k x a π f →
      (∫ ω, f ω (x ω k h,a ω k h) (x ω k (h+1)) ∂μ) =
        ∫ ω, ∫ z, f ω (x ω k h,a ω k h) z ∂M.P h (x ω k h,a ω k h) ∂μ

theorem known_policy_test {S A : ℕ} {Ω : Type*} (H k h : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hh : h < H) (f : Ω → Fin S × Fin A → ℝ) (hf : knownBefore H k x a π f) :
    knownBefore H k x a π (fun ω s => f ω (s,π ω k h s)) := by
  intro ω ω' hp hr
  funext s
  dsimp only
  rw [hf ω ω' hp hr, hr h hh]

theorem transition_average {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (k h : ℕ) (hk : k < K) (hh : h < H)
    (v : Ω → Fin S → ℝ) (hv : knownBefore H k x a π v) :
    (∫ ω, v ω (x ω k (h+1)) ∂μ) =
      ∫ ω, ∫ z, v ω z ∂M.P h (x ω k h,a ω k h) ∂μ := by
  have hs := ((hr k hk).2 h hh).2 (fun ω _ z => v ω z) (by
    intro ω ω' ht he
    dsimp only
    rw [hv ω ω' ht he])
  exact hs

theorem state_occupancy {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (k h : ℕ) (hk : k < K) (hh : h ≤ H)
    (v : Ω → Fin S → ℝ) (hv : knownBefore H k x a π v) :
    (∫ ω, v ω (x ω k h) ∂μ) =
      ∫ ω, ∫ z, v ω z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) (π ω k) h ∂μ := by
  induction h generalizing v with
  | zero =>
    simp_rw [(hr k hk).1, RL.BellmanRank.stateLaw, integral_dirac]
  | succ h ih =>
    have hh' : h < H := hh
    let f := fun ω p => ∫ z, v ω z ∂M.P h p
    have hf : knownBefore H k x a π f := by
      intro ω ω' ht he
      unfold f
      rw [hv ω ω' ht he]
    have hu := ih hh'.le _ (known_policy_test H k h x a π hh' f hf)
    rw [transition_average μ M s₀ H K x a π hr k h hk hh' v hv]
    simp_rw [((hr k hk).2 h hh').1]
    refine hu.trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
    intro ω
    have mp : ∀ i, Measurable (π ω k i) := fun _ => measurable_of_finite _
    haveI := (RL.BellmanRank.occupancy_laws M (Measure.dirac s₀) (π ω k) mp (h+1)).1
    dsimp only
    rw [RL.BellmanRank.next_mean M (Measure.dirac s₀) _ mp h (v ω) Integrable.of_finite,
      RL.BellmanRank.pairLaw, integral_map (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]

end BanditRLProof.RL.TabularExploration
