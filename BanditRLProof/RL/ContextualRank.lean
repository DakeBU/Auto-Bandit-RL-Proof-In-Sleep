import BanditRLProof.RL.LinearColumns

/-!
Agarwal et al., June 27, 2026. Proposition 8.3, p. 97. One-stage contextual linear Q
rank and the iterated expectation for real reward kernels.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem reward_kernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (μ : Measure S) (q : ℕ → S × A → ℝ)
    (π ρ : ℕ → S → A) (hp : ∀ h, Measurable (π h)) (hc : consistent 1 q ρ)
    (K : Kernel (S × A) ℝ) [IsMarkovKernel K]
    (hi : ∀ x, Integrable (fun r => r) (K x))
    (hm : ∀ x, (∫ r, r ∂K x) = M.r 0 x) :
    qError M μ 1 0 π q = ∫ s, (∫ r, q 0 (s,π 0 s) - r ∂K (s,π 0 s)) ∂μ := by
  rw [(error_actions M μ 1 0 Nat.one_pos π ρ q hp hc).2.1,stateLaw]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  dsimp only
  rw [integral_sub (integrable_const (q 0 (s,π 0 s))) (hi (s,π 0 s)),hm]
  simp [stepMean,residual,predicted]

theorem contextual_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (d : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (θ : F → EuclideanSpace ℝ (Fin d)) (π : F → ℕ → S → A) (R : ℝ),
    Measurable φ → (∀ x, ‖φ x‖ ≤ 1) → (∀ x, M.r 0 x = ⟪u,φ x⟫) →
    (∀ g, ‖θ g‖ ≤ R) →
    let Q := fun g (_ : ℕ) => table (fun y => (φ y).ofLp) (θ g).ofLp
    (∀ g, consistent 1 (Q g) (π g)) →
    qRank M μ 1 d Q π ∧
    factors (fun f g => qError M μ 1 0 (π f) (Q g))
      (fun f => ∫ s, φ (s,π f 0 s) ∂μ) (fun g => θ g - u) 1 (max 1 (R+‖u‖)) ∧
    ∀ (K : Kernel (S × A) ℝ) [IsMarkovKernel K],
      (∀ x, Integrable (fun r => r) (K x)) →
      (∀ x, (∫ r, r ∂K x) = M.r 0 x) →
      ∀ f g, qError M μ 1 0 (π f) (Q g) =
        ∫ s, (∫ r, Q g 0 (s,π f 0 s) - r ∂K (s,π f 0 s)) ∂μ := by
  intro S A F _ _ _ M μ _ d φ u θ π R hm hb hr ht Q hc
  have hq (g : F) (h : ℕ) (_ : h < 1) (x : S × A) : |Q g h x| ≤ R :=
    (table_size φ hb (θ g) x).trans (ht g)
  have hu (h : ℕ) (_ : h < 1) (g : F) : ‖θ g - u‖ ≤ R + ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add (ht g) le_rfl)
  have he (h : ℕ) (hh : h < 1) (g : F) (x : S × A) :
      stepMean M 1 h (Q g) x = ⟪θ g - u,φ x⟫ := by
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)
    rw [inner_sub_left]
    simp [stepMean,residual,predicted,Q,hr,table_inner]
  obtain ⟨hk,hf⟩ := linear_columns M μ 1 d φ Q π (fun _ g => θ g - u)
    R (R+‖u‖) hm hb hc hq hu he
  refine ⟨hk,?_,fun K _ hi ha f g => reward_kernel M μ (Q g) (π f) (π g)
    (hc f).1 (hc g) K hi ha⟩
  have hx (f : F) : (∫ x, φ x ∂pairLaw M μ (π f) 0) = ∫ s, φ (s,π f 0 s) ∂μ := by
    rw [pairLaw,stateLaw]
    exact integral_map (φ := fun s => (s,π f 0 s))
      (measurable_id.prodMk ((hc f).1 0)).aemeasurable hm.aestronglyMeasurable
  simpa only [hx] using hf 0 Nat.one_pos

end BanditRLProof.RL.BellmanRank
