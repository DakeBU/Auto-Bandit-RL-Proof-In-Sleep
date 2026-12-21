import BanditRLProof.OnlineMirrorPlay
import BanditRLProof.OnlineAdaptivePotential

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.11, pp. 67–68. Sum the inequalities over the played points.
For constant steps, charge only the initial divergence.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem mirror_weighted_sum (a w c r : ℕ → ℝ) (M : ℝ) (T : ℕ) (hT : 0 < T)
    (hw : ∀ t < T, 0 ≤ w t) (hmono : ∀ t, t+1 < T → w t ≤ w (t+1))
    (hb : ∀ t < T, a t ≤ M) (hend : 0 ≤ a T)
    (h : ∀ t < T, c t ≤ (a t - a (t+1)) * w t + r t) :
    ∑ t ∈ range T, c t ≤ M * w (T-1) + ∑ t ∈ range T, r t := by
  have hs := Finset.sum_le_sum (s := range T) (fun t ht => h t (mem_range.mp ht))
  rw [sum_add_distrib] at hs
  refine hs.trans (add_le_add_left ?_ _)
  have hp := BanditRL.OnlineAdaptivePotential.weighted_potential_sum a w M T hT hw hmono hb
  exact hp.trans (sub_le_self _ (mul_nonneg hend (hw _ (by omega))))

theorem mirror_constant_sum (a c r : ℕ → ℝ) (w : ℝ) (T : ℕ)
    (hw : 0 ≤ w) (hend : 0 ≤ a T)
    (h : ∀ t < T, c t ≤ (a t - a (t+1)) * w + r t) :
    ∑ t ∈ range T, c t ≤ a 0 * w + ∑ t ∈ range T, r t := by
  have hs := Finset.sum_le_sum (s := range T) (fun t ht => h t (mem_range.mp ht))
  rw [sum_add_distrib,← Finset.sum_mul,Finset.sum_range_sub'] at hs
  exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_self _ hend) hw) _)

theorem trace_regret :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ψ : E → ℝ) (X V : Set E) (μ : ℝ), mirrorModel p ψ X V μ →
    ∀ (x₀ : E) (η : ℕ → ℝ) (g x : ℕ → E) (T : ℕ) (hT : 0 < T),
    (∀ t < T, 0 < η t) → mirrorPlays ψ X V x₀ η g x T →
    ∀ ℓ : ℕ → E → ℝ, (∀ t < T,
      g t ∈ SourceSubdifferential (restrictedPenalty V (ℓ t)) (x t)) →
    ∀ u ∈ V,
      let R := ∑ t ∈ range T, (ℓ t (x t) - ℓ t u)
      let M := (range T).sup' (nonempty_range_iff.mpr (Nat.ne_of_gt hT)) (fun t => divergence ψ u (x t))
      ((∀ t, t + 1 < T → η (t+1) ≤ η t) →
        R ≤ M / η (T-1) + (1/(2*μ)) * ∑ t ∈ range T, η t * (dualSize p (g t))^2) ∧
      (∀ h : ℝ, 0 < h → (∀ t < T, η t = h) →
        R ≤ divergence ψ u x₀ / h + h/(2*μ) * ∑ t ∈ range T, (dualSize p (g t))^2) := by
  intro E inst ip fd p ψ X V μ m x₀ η g x T hT hη h ℓ hg u hu R M
  let a := fun t => divergence ψ u (x t)
  let c := fun t => ℓ t (x t) - ℓ t u
  let q := fun t => (dualSize p (g t))^2
  have he := (h.2.1 T le_rfl).1
  have hend : 0 ≤ a T := divergence_nonneg X ψ m.1.1.convexOn u (x T)
    (m.1.2.2.2.2.2.1 hu) (interior_subset he.2)
    (m.1.2.1.differentiableAt (isOpen_interior.mem_nhds he.2))
  have hb (t) (ht : t < T) :
      c t ≤ (a t - a (t+1)) * (η t)⁻¹ + η t/(2*μ) * q t :=
    plays_bound m h ht (hη t ht) (hg t ht) hu
  constructor
  · intro hmono
    have hp := mirror_weighted_sum a (fun t => (η t)⁻¹) c (fun t => η t/(2*μ) * q t) M T hT
      (fun t ht => (inv_pos.mpr (hη t ht)).le)
      (fun t ht => by simpa only [one_div] using
        (one_div_le_one_div_of_le (hη _ ht) (hmono t ht)))
      (fun t ht => Finset.le_sup' (f := a) (mem_range.mpr ht)) hend hb
    refine hp.trans (le_of_eq ?_)
    rw [div_eq_mul_inv,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    unfold q
    ring
  · intro k hk heq
    have hp := mirror_constant_sum a c (fun t => k/(2*μ) * q t) k⁻¹ T (inv_pos.mpr hk).le
      hend (fun t ht => by simpa only [heq t ht] using hb t ht)
    refine hp.trans (le_of_eq ?_)
    unfold a q
    rw [h.1,div_eq_mul_inv (divergence ψ u x₀) k,Finset.mul_sum]

end BanditRL.OnlineConvex
