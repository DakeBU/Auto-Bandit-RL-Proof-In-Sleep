import BanditRLProof.RL.TieSelection
import BanditRLProof.RL.StateCollision
import BanditRLProof.RL.QStability
import Mathlib.MeasureTheory.Integral.Prod

/-!
Agarwal et al., June 27, 2026. Stage-local V loss in Lemma A.19(2), pp. 197–198. A fixed choice using the tied
score permits an admissible weight to fit all sampled actions at distinct states.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.DiscountedRL

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- A uniform state with a fair action and a deterministic return to that state. -/
def repeatedLaw (n : ℕ) [NeZero n] : Measure (Fin n × Bool × Fin n) :=
  (uniformPairs n).map (fun z => (z.1,z.2,z.1))

/-- The importance-weighted residual under uniform exploration over a finite action type. -/
def vLoss {S A : Type*} [Fintype A] {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (r : S → A → ℝ) (π : EuclideanSpace ℝ (Fin d) → S → A)
    (u v : EuclideanSpace ℝ (Fin d)) (z : S × A × S) : ℝ :=
  open Classical in
  if z.2.1 = π u z.1 then (Fintype.card A:ℝ) * qLoss φ r u v z else 0

/-- Both actions have the same one-dimensional feature in each state. -/
def tieFeature (n : ℕ) (s : Fin n) (_ : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => level n s)

/-- Choose an action by applying a fixed rule to the common score. -/
def tiePolicy (n : ℕ) (τ : ℝ → Bool) (u : EuclideanSpace ℝ (Fin 1)) (s : Fin n) : Bool :=
  τ (u.ofLp ⬝ᵥ (tieFeature n s false).ofLp)

theorem tie_loss (n : ℕ) (τ : ℝ → Bool) (u : EuclideanSpace ℝ (Fin 1))
    (s : Fin n) (a : Bool) :
    vLoss (tieFeature n) (fun _ _ => 1) (tiePolicy n τ) u u (s,a,s) =
      if a = tiePolicy n τ u s then -2 else 0 := by
  classical
  have eq : (⨆ b, u.ofLp ⬝ᵥ (tieFeature n s b).ofLp) =
      u.ofLp ⬝ᵥ (tieFeature n s a).ofLp := by
    unfold tieFeature
    rw [ciSup_const]
  simp [vLoss, qLoss,eq]

theorem tie_mean (n : ℕ) [NeZero n] (τ : ℝ → Bool) (u : EuclideanSpace ℝ (Fin 1)) :
    (∫ z, vLoss (tieFeature n) (fun _ _ => 1) (tiePolicy n τ) u u z ∂repeatedLaw n) = -1 := by
  unfold repeatedLaw uniformPairs
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, integral_prod _ Integrable.of_finite]
  have h (s : Fin n) :
      (∫ a, vLoss (tieFeature n) (fun _ _ => 1) (tiePolicy n τ) u u (s,a,s) ∂fairBit) = -1 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [tie_loss,fair_mass,smul_eq_mul]
    cases tiePolicy n τ u s <;> norm_num [Fintype.sum_bool]
  simp only [h]
  simp

theorem score_fit :
  ∀ (n m : ℕ) [NeZero n], 0 < m →
    let φ := tieFeature n
    let r := fun (_ : Fin n) (_ : Bool) => (1:ℝ)
    let C := weights φ 1 2
    (∀ s a, ‖φ s a‖ ≤ 1) ∧ (∀ s a, r s a ∈ Icc 0 1) ∧
    ∃ τ : ℝ → Bool, Measurable τ ∧
      (∀ (u : EuclideanSpace ℝ (Fin 1)) s a, u.ofLp ⬝ᵥ (φ s a).ofLp ≤ u.ofLp ⬝ᵥ (φ s (tiePolicy n τ u s)).ofLp) ∧
      ∀ D : Fin m → Fin n × Bool, Function.Injective (fun i => (D i).1) →
      ∃ u ∈ C,
        let f := vLoss φ r (tiePolicy n τ) u u
        (∫ z, f z ∂repeatedLaw n) = -1 ∧
        (∀ i, f ((D i).1,(D i).2,(D i).1) = -2) ∧
        deviation (repeatedLaw n) f (fun i => ((D i).1,(D i).2,(D i).1)) = 1 := by
  intro n m hn hm φ r C
  have hlevel (s : Fin n) : level n s ∈ Icc 0 1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    exact ⟨by unfold level; positivity, (div_le_one hn').mpr (by exact_mod_cast s.isLt)⟩
  have norm1 (a : ℝ) (h : a ∈ Icc 0 1) :
      ‖(WithLp.toLp 2 (fun _ : Fin 1 => a) : EuclideanSpace ℝ (Fin 1))‖ ≤ 1 := by
    simpa [EuclideanSpace.norm_eq,abs_of_nonneg h.1] using h.2
  obtain ⟨τ,hτ,realize⟩ := score_selection n
  refine ⟨fun s _ => norm1 _ (hlevel s),fun _ _ => ⟨zero_le_one,le_rfl⟩,
    τ,hτ,fun _ _ _ => le_rfl,?_⟩
  intro D hD
  let h := Function.extend (fun i => (D i).1) (fun i => (D i).2) (fun _ => false)
  obtain ⟨w,hw,fit⟩ := realize h
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => w)
  have score (s : Fin n) (a : Bool) :
      u.ofLp ⬝ᵥ (φ s a).ofLp = w * level n s := by simp [dotProduct,u,φ,tieFeature]
  have hu : u ∈ C := by
    refine ⟨norm1 _ hw,?_⟩
    intro s a
    rw [score,abs_of_nonneg (mul_nonneg hw.1 (hlevel s).1)]
    exact (mul_le_one₀ hw.2 (hlevel s).1 (hlevel s).2).trans (by norm_num)
  refine ⟨u,hu,?_⟩
  intro f
  have hall (i : Fin m) : f ((D i).1,(D i).2,(D i).1) = -2 := by
    have he : tiePolicy n τ u (D i).1 = (D i).2 := by
      change τ (u.ofLp ⬝ᵥ (φ (D i).1 false).ofLp) = _
      rw [score,fit]
      exact hD.extend_apply _ _ i
    exact (tie_loss n τ u _ _).trans (if_pos he.symm)
  have hmean : (∫ z, f z ∂repeatedLaw n) = -1 := tie_mean n τ u
  refine ⟨hmean,hall,?_⟩
  unfold deviation
  simp only [hall,hmean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]
  norm_num

end BanditRLProof.RL.UniformLoss
