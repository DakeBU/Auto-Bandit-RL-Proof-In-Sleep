import BanditRLProof.OnlineCurvedCost

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8, Definition 4.26 and Problem 4.3, pp. 37–38, 43–45, 49.
Work with any chosen global supports on the projected path and global per-round floors. The floors cancel from regret.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def costAbove {E : Type*} (loss : ℕ → E → EReal) (b : ℕ → ℝ) (u : E) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ((loss t u).toReal - b t)

theorem curved_shifted_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ s : ℝ) (_hm : 0 < μ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hp : LegalFeedback V (curvedStep (fun _ => μ)) loss x₁ p T)
    (b : ℕ → ℝ) (hb : ∀ t < T, ∀ y, (b t : EReal) ≤ loss t y)
    (t : ℕ) (ht : t < T) :
    0 ≤ (loss t (output V (curvedStep (fun _ => μ)) loss x₁ p t)).toReal - b t ∧
    ‖selected V (curvedStep (fun _ => μ)) loss x₁ p t‖^2 ≤
      2*s*((loss t (output V (curvedStep (fun _ => μ)) loss x₁ p t)).toReal - b t) := by
  -- Only the path and the self-bound enter this estimate. Positivity is used in the summation.
  have hmem := output_mem V (curvedStep (fun _ => μ)) loss x₁ p hx t
  have hf' := hf t ht
  have e := (self_gap _ _ _ _ hf' _ hmem).1
  have hs' := self_lower _ _ _ _ hf' hs (b t) (hb t ht) _ hmem _ (hp t ht)
  rw [euclidean_dual] at hs'
  refine ⟨sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ?_),hs'⟩
  rw [← e]
  exact hb t ht _

theorem curved_small_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hc : ∀ t < T, curvature (loss t) V.carrier μ)
    (hp : LegalFeedback V (curvedStep (fun _ => μ)) loss x₁ p T)
    (b : ℕ → ℝ) (hb : ∀ t < T, ∀ y, (b t : EReal) ≤ loss t y)
    (G : ℝ) (hg : ∀ t < T, ‖selected V (curvedStep (fun _ => μ)) loss x₁ p t‖ ≤ G)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep (fun _ => μ)) loss x₁ p u T ≤
      curvedLogBound μ s G (costAbove loss b u T) := by
  let η := curvedStep (fun _ => μ)
  let z := fun t => (loss t (output V η loss x₁ p t)).toReal - b t
  let c := fun t => ‖selected V η loss x₁ p t‖
  have hM : 0 ≤ costAbove loss b u T := by
    apply sum_nonneg
    intro t ht
    have e := (self_gap _ _ _ _ (hf t (mem_range.mp ht)) u hu).1
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [← e]
    exact hb t (mem_range.mp ht) u
  have hR : regret V η loss x₁ p u T = (∑ t ∈ range T, z t) - costAbove loss b u T := by
    unfold regret costAbove z
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have en := curved_shifted_energy V μ s hm hs loss x₁ p T hx hf hp b hb
  rw [hR]
  refine curved_log_cost μ s hm hs G _ hM T c z (fun t ht => (en t ht).1)
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hg t ht) 2)
    (fun t ht => (en t ht).2) ?_
  rw [← hR]
  have h := theorem_4_7 V (fun _ => μ) loss x₁ p T hx
    (fun t ht => ⟨(hf t ht).2.1,(hf t ht).2.2.2.1⟩) (fun _ _ => hm) hc hp u hu
  apply h.trans
  rw [Finset.sum_div]
  refine le_of_eq (sum_congr rfl ?_)
  intro i _
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  dsimp only [c,η]
  rw [div_div]
  congr 1
  ring

end BanditRL.OnlineSubgradientPolicy
