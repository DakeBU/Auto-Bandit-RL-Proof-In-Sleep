import BanditRLProof.OnlineLossCurvature

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, with Definition 4.1 on p. 34 and the step argument from p. 101.
Prove that any first point is allowed and every later decision is uniquely determined.
-/

open Set Finset BanditRL.OnlineConvex

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem curved_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ} (h : curvedLosses V ℓ μ T)
    {i : ℕ} (hi : i ≤ T) {z : E} (hz : z ∈ V) :
    ((∑ j ∈ range i, (ℓ j z).toReal : ℝ) : EReal) = ∑ j ∈ range i, ℓ j z := by
  rw [sum_cast]
  exact sum_congr rfl fun j hj =>
    (curved_restrict h j (lt_of_lt_of_le (mem_range.mp hj) hi) z hz).1

theorem closed_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ} (hc : IsClosed V) (h : curvedLosses V ℓ μ T) {i : ℕ} (hi : i ≤ T) :
    LowerSemicontinuousOn (fun z => ∑ j ∈ range i, (ℓ j z).toReal) V := by
  induction i with
  | zero =>
    simp only [sum_range_zero]
    exact continuous_const.continuousOn.lowerSemicontinuousOn
  | succ i ih =>
    have hl : LowerSemicontinuousOn (fun z => (ℓ i z).toReal) V := by
      apply (cuts_iff hc).mp
      intro r
      have he : {z | z ∈ V ∧ (ℓ i z).toReal ≤ r} = V ∩ {z | ℓ i z ≤ (r : EReal)} := by
        ext z
        simp only [mem_inter_iff,mem_setOf_eq]
        apply and_congr_right
        intro hz
        rw [← EReal.coe_le_coe_iff,(curved_restrict h i hi z hz).1]
      rw [he]
      exact hc.inter ((h i hi).2.1 r)
    simpa only [sum_range_succ] using (ih (by omega)).add hl

theorem empty_choices {E : Type*} (V : Set E) (ℓ : ℕ → E → EReal) :
    choices V 0 ℓ 0 = V := by
  ext z
  simp [choices,obj]

theorem exact_decisions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ}
    (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ T)
    (h0 : 0 < T → 0 < μ 0) :
    (∃ x, play V 0 ℓ x (T+1)) ∧ ∀ i < T, ∃! z, z ∈ choices V 0 ℓ (i+1) := by
  have he (i : ℕ) (hi : i < T) : ∃! z, z ∈ choices V 0 ℓ (i+1) := by
    have hs := chord_restriction (curved_total hn hv h (show i+1 ≤ T from hi))
      (f := fun z => ∑ j ∈ range (i+1), (ℓ j z).toReal)
      (fun _ hz => curved_cast h hi hz)
    have hp := closed_minimum V _ _ ⟨hn,hc,(positive_totals h).mpr h0 i hi,hs,
      (cuts_iff hc).mpr (closed_prefix hc h hi)⟩
    simpa only [choices_iff_min 0 (curved_restrict h) (show i+1 ≤ T from hi),
      Pi.zero_apply,zero_add] using hp
  refine ⟨(decisions V 0 0 ℓ (T+1) hn).1.mpr ?_,he⟩
  intro i hi
  cases i with
  | zero => rw [empty_choices]; exact hn
  | succ i => exact (he i (by omega)).exists

end BanditRL.OnlineLearning.Leader
