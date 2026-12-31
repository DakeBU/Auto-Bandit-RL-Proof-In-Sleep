import BanditRLProof.OnlineSlopeDimension

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 123, the unnumbered regret inequalities after Lemma 7.29.
Prove the spectral and dimension bounds for the online Newton step and construct a run satisfying the bound under uniformly bounded feedback.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem ons_spectral_regret {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ ι → EReal) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T := by
  obtain ⟨b,hb,h⟩ := ons_regret V hn hc hv hρ hμ f x g T hf hL hx hg
  refine ⟨b,hb,fun u hu => (h u hu).trans (add_le_add_right ?_ _)⟩
  have ht := updated_norm_bound hρ hμ (fun i => (g i).ofLp) T
  have he : 1 / (2 * μ) = (1/2) * (1/μ) := by ring
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem ons_energy_regret {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ ι → EReal) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * ρ) * (∑ i ∈ range T, ‖g i‖^2) := by
  obtain ⟨b,hb,h⟩ := ons_spectral_regret V hn hc hv hρ hμ f x g T hf hL hx hg
  refine ⟨b,hb,fun u hu => (h u hu).trans (add_le_add_right ?_ _)⟩
  refine (mul_le_mul_of_nonneg_left (spectral_linear_bound hρ hμ g T)
    (show (0:ℝ) ≤ 1 / (2 * μ) by positivity)).trans ?_
  apply le_of_eq
  field_simp

theorem ons_dimension_regret {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ ι → EReal) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i))
    (hd : 0 < Fintype.card ι) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T ∧
      newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T ≤
        newtonPenalty ρ u - b + (Fintype.card ι : ℝ) / (2 * μ) *
          Real.log (1 + μ * T * L^2 / ((Fintype.card ι : ℝ) * ρ)) := by
  obtain ⟨b,hmin,h⟩ := ons_spectral_regret V hn hc hv hρ hμ f x g T hf hL hx hg
  refine ⟨b,hmin,fun u hu => ⟨h u hu,add_le_add_right ?_ _⟩⟩
  refine (mul_le_mul_of_nonneg_left (spectral_dimension_bound hρ hμ hd g T hb)
    (show (0:ℝ) ≤ 1 / (2 * μ) by positivity)).trans ?_
  apply le_of_eq
  ring

theorem ons_bounded_run {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ ι → EReal) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hd : 0 < Fintype.card ι) {L : ℝ}
    (hb : ∀ i < T, ∀ z ∈ V, ∀ v ∈ SourceSubdifferential (f i) z, ‖v‖ ≤ L) :
    ∃ x g b, onsDecisions V ρ μ x g T ∧ (∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) ∧
      IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
        comparatorRegret (fun i z => (f i z).toReal) x u T ≤
          newtonPenalty ρ u - b + (Fintype.card ι : ℝ) / (2 * μ) *
            Real.log (1 + μ * T * L^2 / ((Fintype.card ι : ℝ) * ρ)) := by
  obtain ⟨x,g,hx,hs⟩ := algorithm_7_6 V hn hc hv hρ hμ f T hf
  have hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i) := fun i hi => (hs i hi).2
  have hg' : ∀ i < T, ‖g i‖ ≤ L := fun i hi => hb i hi _ (hx i hi).1 _ (hg i hi)
  obtain ⟨b,hmin,h⟩ := ons_dimension_regret V hn hc hv hρ hμ f x g T hf hL hx hg hd hg'
  exact ⟨x,g,b,hx,hg,hmin,fun u hu => (h u hu).1.trans (h u hu).2⟩

end BanditRL.OnlineLearning.Leader
