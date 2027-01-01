import BanditRLProof.OnlineVariableLeader
import BanditRLProof.OnlineCurvatureSum
import BanditRLProof.OnlineHarmonicRegret

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, with Definition 4.1 on p. 34 and the step argument from p. 101.
Restrict the actual losses and compute the curvature of every prefix.
-/

open Set Finset BanditRL.OnlineConvex

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def curvedLosses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ℓ : ℕ → E → EReal) (μ : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ i < T, normCurvature (fun z => ‖z‖) (ℓ i) V (μ i) ∧ SourceClosed (ℓ i) ∧
    ∀ x ∈ V, ∃ g : E →L[ℝ] ℝ, ∀ z, ℓ i x + (g (z-x) : EReal) ≤ ℓ i z

theorem curved_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ} (h : curvedLosses V ℓ μ T) :
    supportedLosses V ℓ T := by
  intro i hi x hx
  have hf := (h i hi).1
  have he (y : E) (hy : y ∈ V) : ((ℓ i y).toReal : EReal) = ℓ i y :=
    EReal.coe_toReal (hf.2.2.2.1 hy).ne (hf.2.1.1 y)
  obtain ⟨g,hg⟩ := (h i hi).2.2 x hx
  refine ⟨he x hx,g,?_⟩
  intro z hz
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,he x hx,he z hz]
  exact hg z

theorem positive_totals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ} (h : curvedLosses V ℓ μ T) :
    (∀ i < T, 0 < ∑ j ∈ range (i+1), μ j) ↔ (0 < T → 0 < μ 0) := by
  constructor
  · intro hp hT
    simpa using hp 0 hT
  · intro h0 i hi
    apply sum_pos'
    · intro j hj
      exact (h j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hi)).1.2.2.1
    · exact ⟨0,mem_range.mpr (by omega),h0 (by omega)⟩

theorem curved_total {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ}
    (hn : V.Nonempty) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ T) {i : ℕ} (hi : i ≤ T) :
    normCurvature (fun z => ‖z‖) (fun z => ∑ j ∈ range i, ℓ j z) V
      (∑ j ∈ range i, μ j) := by
  apply finite_sum_curvature _ hn hv (range i) ℓ μ
  · intro j hj
    exact (h j (lt_of_lt_of_le (mem_range.mp hj) hi)).1
  · exact ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩

theorem chord_restriction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {F : E → EReal} {f : E → ℝ} {a : ℝ}
    (hs : normCurvature (fun z => ‖z‖) F V a)
    (he : ∀ z ∈ V, (f z : EReal) = F z) : StrongConvexOn V a f := by
  have hv := hs.2.2.2.2.1
  have hh := (curvature_real_iff hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hv).mp hs
  refine ⟨hv,?_⟩
  intro x hx y hy p q hp hq hpq
  rcases hp.eq_or_lt with h0 | ht
  · subst p
    simp at hpq
    simp [hpq]
  rcases hq.eq_or_lt with h0 | hu
  · subst q
    simp at hpq
    simp [hpq]
  have hc := hh x hx y hy p ht (by linarith)
  have hq' : q = 1-p := by linarith
  subst q
  rw [← he x hx,← he y hy,← he _ (hv hx hy hp hq hpq)] at hc
  simp only [EReal.toReal_coe] at hc
  simp only [smul_eq_mul]
  linarith only [hc]

end BanditRL.OnlineLearning.Leader
