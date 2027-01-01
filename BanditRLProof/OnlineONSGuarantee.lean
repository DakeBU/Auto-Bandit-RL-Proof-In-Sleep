import BanditRLProof.OnlineONSDecisions

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 122, Algorithm 7.6, Equation (7.12) and the bound before Lemma 7.29.
Construct a legal run and bound regret for every legal run under the directional condition.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem ons_generate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (G : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : ℕ) :
    ∃ x, onsDecisions V ρ μ x (fun i => G i (x i)) T := by
  obtain ⟨x,hx⟩ := newton_generate V hn hc hv hρ (fun i z => onsIncrement μ (G i z))
    G T (fun i _ z _ => ons_psd hμ.le (G i z))
  exact ⟨x,(ons_play V ρ hμ x _ T).mpr hx⟩

theorem algorithm_7_6 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ ι → EReal) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty) :
    ∃ x g, onsDecisions V ρ μ x g T ∧ ∀ i < T,
      (∃ r : ℝ, f i (x i) = r) ∧ g i ∈ SourceSubdifferential (f i) (x i) := by
  classical
  let G := fun i z => if h : (SourceSubdifferential (f i) z).Nonempty then h.choose else 0
  obtain ⟨x,hx⟩ := ons_generate V hn hc hv hρ hμ G T
  refine ⟨x,fun i => G i (x i),hx,fun i hi => ?_⟩
  have hp := (hf i hi).1
  have hs := (hf i hi).2 _ (hx i hi).1
  have hg : G i (x i) ∈ SourceSubdifferential (f i) (x i) := by
    simp only [G,dif_pos hs]
    exact hs.choose_spec
  have hfin := subgradient_point_finite (f i) hp (x i) _ hg
  exact ⟨⟨_,(EReal.coe_toReal (ne_of_lt hfin) (hp.1 _)).symm⟩,hg⟩

theorem ons_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ μ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    newtonMatrix ρ (fun i => onsIncrement μ (g i)) t =
      ρ • (1 : Matrix ι ι ℝ) + μ • ∑ i ∈ range t, rankOneGram (g i).ofLp := by
  simp only [newtonMatrix,onsIncrement,Finset.smul_sum]

theorem ons_regret {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ ι → EReal) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T,
          matrixNorm (newtonMatrix ρ (fun i => onsIncrement μ (g i)) (i+1))⁻¹ (g i)^2 := by
  have hL' : ∀ i < T, matrixLower V (f i) (x i) (g i) (onsIncrement μ (g i)) := by
    intro i hi
    exact (equation_7_12 V (f i) (hf i hi).1 (hf i hi).2 hμ).mp
      (hL i hi) _ (hx i hi).1 _ (hg i hi)
  obtain ⟨b,hb,h⟩ := equation_7_11 V hn hc hv hρ f (fun i => onsIncrement μ (g i))
    x g T hf hL' ((ons_play V ρ hμ x g T).mp hx)
  refine ⟨b,hb,fun u hu => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h u hu
  exact h₁.trans (h₂.le.trans h₃)

end BanditRL.OnlineLearning.Leader
