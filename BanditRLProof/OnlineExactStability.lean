import BanditRLProof.OnlineExactDecisions

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, with Definition 4.1 on p. 34 and the step argument from p. 101.
Apply the ordinary stability bound to the current prefix and telescope directly to a comparator.
-/

open Set Finset BanditRL.OnlineConvex

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem exact_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ}
    (hn : V.Nonempty) (hv : Convex ℝ V) (h : curvedLosses V ℓ μ T)
    (h0 : 0 < T → 0 < μ 0) {i : ℕ} (hi : i < T)
    {x y : E} (hx : x ∈ choices V 0 ℓ i) (hy : y ∈ V) (g : E →L[ℝ] ℝ)
    (hg : ∀ z, ℓ i x + (g (z-x) : EReal) ≤ ℓ i z) :
    (obj 0 ℓ i x).toReal - (obj 0 ℓ (i+1) y).toReal + (ℓ i x).toReal ≤
      ‖g‖^2 / (2 * ∑ j ∈ range (i+1), μ j) := by
  let F := fun z => obj 0 ℓ i z + ℓ i z
  have hs : normCurvature (fun z => ‖z‖) F V (∑ j ∈ range (i+1), μ j) := by
    simpa only [F,obj,Pi.zero_apply,EReal.coe_zero,zero_add,sum_range_succ] using
      curved_total hn hv h (show i+1 ≤ T from hi)
  have hf (z : E) (hz : z ∈ V) : ((F z).toReal : EReal) = F z :=
    EReal.coe_toReal (hs.2.2.2.1 hz).ne (hs.2.1.1 z)
  have hh := chord_restriction (f := fun z => (F z).toReal) hs hf
  have hb := ordinary_step V 0 ℓ i _ x y g hx hy ((positive_totals h).mpr h0 i hi)
    hf hh (fun z _ => hg z)
  simpa only [Pi.zero_apply,sub_self,add_zero] using hb.1.trans hb.2

theorem chain_comparator {E : Type*} {V : Set E} {ℓ : ℕ → E → EReal} {T : ℕ}
    {x : ℕ → E} (hx : play V 0 ℓ x T) {u : E} (hu : u ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < T, ∀ y ∈ V,
      (obj 0 ℓ i (x i)).toReal - (obj 0 ℓ (i+1) y).toReal + (ℓ i (x i)).toReal ≤ c i) :
    (∑ i ∈ range T, (ℓ i (x i)).toReal) - (obj 0 ℓ T u).toReal ≤ ∑ i ∈ range T, c i := by
  let y := fun i => if i < T then x i else u
  let P := fun i => (obj 0 ℓ i (y i)).toReal
  have he : (∑ i ∈ range T, (P i - P (i+1) + (ℓ i (x i)).toReal)) ≤
      ∑ i ∈ range T, c i := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hy : y (i+1) ∈ V := by
      dsimp only [y]
      split
      · exact (hx _ (by omega)).1
      · exact hu
    have hf : y i = x i := if_pos hi'
    simpa only [P,hf] using hs i hi' (y (i+1)) hy
  have hnil : P 0 = 0 := by simp [P,obj]
  have hend : P T = (obj 0 ℓ T u).toReal := by simp [P,y]
  rw [sum_add_distrib,sum_range_sub' P,hnil,hend] at he
  linarith

theorem exact_regret {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ} {T : ℕ}
    (hv : Convex ℝ V) (h : curvedLosses V ℓ μ T) (h0 : 0 < T → 0 < μ 0)
    {x : ℕ → E} (hx : play V 0 ℓ x T) {u : E} (hu : u ∈ V) (g : ℕ → E →L[ℝ] ℝ)
    (hg : ∀ i < T, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z) :
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      1/2 * ∑ i ∈ range T, ‖g i‖^2 / (∑ j ∈ range (i+1), μ j) := by
  have hs := chain_comparator hx hu
    (fun i => ‖g i‖^2 / (2 * ∑ j ∈ range (i+1), μ j))
    (fun i hi _ hy => exact_stability ⟨u,hu⟩ hv h h0 hi (hx i hi) hy (g i) (hg i hi))
  rw [obj_on_set 0 (curved_restrict h) le_rfl hu,EReal.toReal_coe,
    Pi.zero_apply,Pi.zero_apply,zero_add] at hs
  unfold comparatorRegret
  apply hs.trans_eq
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

end BanditRL.OnlineLearning.Leader
