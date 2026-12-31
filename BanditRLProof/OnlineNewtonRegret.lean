import BanditRLProof.OnlineNewtonStability

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.11).
Telescope to a common comparator and retain the full three-part comparison in Equation (7.11).
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem newton_model_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (u : EuclideanSpace ℝ ι) :
    comparatorRegret (newtonLoss A x g) x u T = (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) := by
  unfold comparatorRegret
  rw [← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold newtonLoss matrixModel
  rw [semidefinite_reverse (A i) (x i) u,inner_sub_right]
  simp [matrixNorm]
  ring

theorem regularized_chain {X : Type*}
    (V : Set X) (ψ : X → ℝ) (ℓ : ℕ → X → ℝ) (x : ℕ → X) (T : ℕ) (b : ℝ)
    (hb : IsLeast (ψ '' V) b) (hi : 0 < T → ψ (x 0) = b)
    (hx : ∀ i < T, x i ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < T, ∀ y ∈ V,
      (ψ (x i) + ∑ j ∈ range i, ℓ j (x i)) - (ψ y + ∑ j ∈ range (i+1), ℓ j y) +
        ℓ i (x i) ≤ c i) (u : X) (hu : u ∈ V) :
    comparatorRegret ℓ x u T ≤ ψ u - b + ∑ i ∈ range T, c i := by
  by_cases hT : 0 < T
  · let y := fun i => if i < T then x i else u
    let P := fun i => ψ (y i) + ∑ j ∈ range i, ℓ j (y i)
    have h : (∑ i ∈ range T, (P i - P (i+1) + ℓ i (x i))) ≤ ∑ i ∈ range T, c i := by
      refine sum_le_sum fun i hi' => ?_
      have ht := mem_range.mp hi'
      have hy : y (i+1) ∈ V := by
        dsimp only [y]
        split
        · exact hx _ (by omega)
        · exact hu
      have he : y i = x i := if_pos ht
      simpa only [P,he] using hs i ht (y (i+1)) hy
    have hz : P 0 = b := by simp [P,y,hT,hi hT]
    have he : P T = ψ u + ∑ i ∈ range T, ℓ i u := by simp [P,y]
    rw [sum_add_distrib,sum_range_sub' P,hz,he] at h
    unfold comparatorRegret
    linarith only [h]
  · have hl := hb.2 (Set.mem_image_of_mem ψ hu)
    simpa [comparatorRegret,show T = 0 by omega] using sub_nonneg.mpr hl

theorem newton_regret {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      comparatorRegret (newtonLoss A x g) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T, matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 := by
  obtain ⟨b,hb,hi⟩ := newton_initial V hn hc hv hρ A x g T hx
  refine ⟨b,hb,fun u hu => ?_⟩
  rw [mul_sum]
  exact regularized_chain V (newtonPenalty ρ) (newtonLoss A x g) x T b hb hi
    (fun i h => (hx i h).1) _ (newton_stability V hv hρ A x g T hA hx) u hu

theorem equation_7_11 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℕ → EuclideanSpace ℝ ι → EReal)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hl : ∀ i < T, matrixLower V (f i) (x i) (g i) (A i))
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) ∧
      (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) =
        comparatorRegret (newtonLoss A x g) x u T ∧
      comparatorRegret (newtonLoss A x g) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T, matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 := by
  obtain ⟨b,hb,h⟩ := newton_regret V hn hc hv hρ A x g T
    (fun i hi => (hl i hi).2.2.1) hx
  refine ⟨b,hb,fun u hu => ?_⟩
  have he := newton_model_gap A x g T u
  refine ⟨?_,he.symm,h u hu⟩
  rw [← he]
  exact matrix_model_transfer V f A x g T hf hl u hu

end BanditRL.OnlineLearning.Leader
