import BanditRLProof.OnlineMirrorRegret
import BanditRLProof.OnlineAdaptiveEnergy

/-!
Orabona, arXiv 1912.13213v10, Page 68, after Theorem 6.11. Use square root weights including zero
and separate the zero diameter case.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

/-- Rate on p. 68 with step one on a zero energy prefix or for zero diameter. -/
def mirrorRate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (g : ℕ → E) (μ D : ℝ) (t : ℕ) : ℝ :=
  let S := ∑ i ∈ range (t+1), (dualSize p (g i))^2
  if D = 0 ∨ S = 0 then 1 else D * Real.sqrt μ / Real.sqrt S

theorem mirror_rate_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (g : ℕ → E) {μ D : ℝ} (hm : 0 < μ) (hD : 0 ≤ D) (t : ℕ) :
    0 < mirrorRate p g μ D t := by
  unfold mirrorRate
  dsimp only
  split_ifs with h
  · exact one_pos
  · have hd := hD.lt_of_ne (Ne.symm (not_or.mp h).1)
    have hs : 0 < ∑ i ∈ range (t+1), (dualSize p (g i))^2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm (not_or.mp h).2)
    exact div_pos (mul_pos hd (Real.sqrt_pos.mpr hm)) (Real.sqrt_pos.mpr hs)

theorem mirror_root_sum (a q c : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {μ D : ℝ}
    (hm : 0 < μ) (hd : 0 < D) (hn : ∀ t, 0 ≤ q t)
    (hb : ∀ t < T, a t ≤ D^2) (hend : 0 ≤ a T)
    (h : ∀ t < T, c t ≤
      (a t - a (t+1)) * (Real.sqrt (∑ i ∈ range (t+1), q i) / (D * Real.sqrt μ)) +
        D / (2 * Real.sqrt μ) * (q t / Real.sqrt (∑ i ∈ range (t+1), q i))) :
    ∑ t ∈ range T, c t ≤ 2 * D / Real.sqrt μ * Real.sqrt (∑ t ∈ range T, q t) := by
  let S := fun t => Real.sqrt (∑ i ∈ range (t+1), q i)
  let w := fun t => S t / (D * Real.sqrt μ)
  have hs := Real.sqrt_pos.mpr hm
  have hw (t : ℕ) (_ : t < T) : 0 ≤ w t :=
    div_nonneg (Real.sqrt_nonneg _) (mul_pos hd hs).le
  have mono (t : ℕ) (_ : t+1 < T) : w t ≤ w (t+1) := by
    apply div_le_div_of_nonneg_right _ (mul_pos hd hs).le
    unfold S
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_range_succ q (t+1)]
    exact le_add_of_nonneg_right (hn _)
  have bound := mirror_weighted_sum a w c (fun t => D/(2*Real.sqrt μ) * (q t/S t))
    (D^2) T hT hw mono hb hend h
  have he := BanditRL.OnlineAdaptiveEnergy.sum_div_sqrt_prefix q T (fun i _ => hn i)
  rw [← Finset.mul_sum] at bound
  refine bound.trans ((add_le_add_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ D / (2 * Real.sqrt μ))) _).trans (le_of_eq ?_))
  dsimp [w,S]
  rw [Nat.sub_add_cancel hT]
  field_simp
  ring
theorem mirror_adaptive_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ D : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} {g x : ℕ → E} {T : ℕ} (hd : 0 < D)
    (h : mirrorPlays ψ X V x₀ (mirrorRate p g μ D) g x T)
    {t : ℕ} (ht : t < T) {ℓ : E → ℝ}
    (hg : g t ∈ SourceSubdifferential (restrictedPenalty V ℓ) (x t)) {u : E} (hu : u ∈ V) :
    let S := ∑ i ∈ range (t+1), (dualSize p (g i))^2
    ℓ (x t) - ℓ u ≤
      (divergence ψ u (x t) - divergence ψ u (x (t+1))) *
        (Real.sqrt S / (D * Real.sqrt μ)) +
      D / (2 * Real.sqrt μ) * ((dualSize p (g t))^2 / Real.sqrt S) := by
  intro S
  have hm := m.2.2.1
  have hn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with he | hs
  · have hq : (dualSize p (g t))^2 ≤ S :=
      Finset.single_le_sum (f := fun i => (dualSize p (g i))^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self t))
    have hz : dualSize p (g t) = 0 := by nlinarith
    have hinner := (dual_bounds m.2.1 (g t)).2.2 (u-x t)
    rw [hz,zero_mul,abs_nonpos_iff] at hinner
    have hu' := hg u
    rw [restricted_eq _ _ (h.2.1 t ht.le).1.1,restricted_eq _ _ hu,← EReal.coe_add,
      EReal.coe_le_coe_iff,hinner,add_zero] at hu'
    simp only [← he,Real.sqrt_zero,zero_div,mul_zero,div_zero,add_zero]
    exact sub_nonpos.mpr hu'
  · have hstep := plays_bound m h ht (mirror_rate_pos p g hm hd.le t) hg hu
    have hr : mirrorRate p g μ D t = D * Real.sqrt μ / Real.sqrt S :=
      if_neg (not_or.mpr ⟨hd.ne',hs.ne'⟩)
    rw [hr,inv_div] at hstep
    refine hstep.trans (le_of_eq ?_)
    congr 1
    have hh := Real.sqrt_pos.mpr hm
    have hk := Real.sqrt_pos.mpr hs
    field_simp
    nlinarith only [Real.sq_sqrt hm.le]

theorem adaptive_trace :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ψ : E → ℝ) (X V : Set E) (μ : ℝ), mirrorModel p ψ X V μ →
    ∀ x₀ ∈ V ∩ interior X, ∀ (D : ℝ), 0 ≤ D → ∀ (g : ℕ → E) (T : ℕ), 0 < T →
    let η := mirrorRate p g μ D
    (∀ t < T, 0 < η t) ∧ (∃ x, mirrorPlays ψ X V x₀ η g x T) ∧
    ∀ x, mirrorPlays ψ X V x₀ η g x T →
    ∀ ℓ : ℕ → E → ℝ, (∀ t < T,
      g t ∈ SourceSubdifferential (restrictedPenalty V (ℓ t)) (x t)) →
    ∀ u ∈ V, (∀ t < T, divergence ψ u (x t) ≤ D^2) →
      (∑ t ∈ range T, (ℓ t (x t) - ℓ t u)) ≤
        2 * D / Real.sqrt μ * Real.sqrt (∑ t ∈ range T, (dualSize p (g t))^2) := by
  intro E inst ip fd p ψ X V μ m x₀ hx₀ D hD g T hT η
  have hm := m.2.2.1
  have hη (t) (_ : t < T) : 0 < η t := mirror_rate_pos p g hm hD t
  refine ⟨hη,mirror_plays p ψ X V μ m x₀ hx₀ η g T hη,?_⟩
  intro x h ℓ hg u hu hb
  have hd (t) (ht : t ≤ T) :=
    m.1.2.1.differentiableAt (isOpen_interior.mem_nhds (h.2.1 t ht).1.2)
  have hux := m.1.2.2.2.2.2.1 hu
  rcases hD.eq_or_lt with he | hp
  · have eq (t) (ht : t ∈ range T) : ℓ t (x t) - ℓ t u = 0 := by
      have ht' := mem_range.mp ht
      have hl := hb t ht'
      rw [← he,zero_pow (by decide : 2 ≠ 0)] at hl
      obtain ⟨_,hn,heq,_⟩ := (strict_tangent X ψ m.1.1.1).2 m.1.1 u hux _
        (interior_subset (h.2.1 t ht'.le).1.2) (hd t ht'.le)
      rw [heq.mp (le_antisymm hl hn),sub_self]
    rw [Finset.sum_eq_zero eq,← he]
    simp
  · have hend := divergence_nonneg X ψ m.1.1.convexOn u (x T) hux
      (interior_subset (h.2.1 T le_rfl).1.2) (hd T le_rfl)
    exact mirror_root_sum (fun t => divergence ψ u (x t)) (fun t => (dualSize p (g t))^2)
      (fun t => ℓ t (x t) - ℓ t u) hT hm hp (fun _ => sq_nonneg _) hb hend
      (fun t ht => mirror_adaptive_step m hp h ht (hg t ht) hu)

end BanditRL.OnlineConvex
