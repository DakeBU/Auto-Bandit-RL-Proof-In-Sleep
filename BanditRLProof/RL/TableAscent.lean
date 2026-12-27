import BanditRLProof.RL.TableDerivative

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 116, 121–124.
Apply Lemma 9.8 to the actual table recursion. Find an index strictly below the horizon with a certified gradient norm.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem tabular_ascent_minimum {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (β : ℝ) (hb : 0 < β) (hs : gradientSmooth (tableObjective J) β)
    (θ : S → A → ℝ) (T : ℕ) (ht : 0 < T)
    (hj : BddAbove (Set.range J)) :
    (range T).inf' (nonempty_range_iff.mpr ht.ne')
      (fun t => tableMagnitude (tableGradient J (gradientTrajectory J (1 / β) θ t)) ^ 2) ≤
        2 * β * (sSup (Set.range J) - J θ) / T := by
  let z := gradientTrajectory J (1/β) θ
  have hx : BddAbove (Set.range (tableObjective J)) := by rwa [table_objective_range]
  have h := lemma_9_8 hb hs (fun t => tableVector (z t)) T
    (fun t _ => vector_trajectory_step J _ θ hs.1 t) hx ht
  have e (t : ℕ) : ‖gradient (tableObjective J) (tableVector (z t))‖ =
      tableMagnitude (tableGradient J (z t)) := by
    rw [gradient_table_vector J _ (hs.1 _), table_vector_norm]
  simp only [e, table_objective_range] at h
  exact h

theorem tabular_ascent_witness {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (β : ℝ) (hb : 0 < β) (hs : gradientSmooth (tableObjective J) β)
    (θ : S → A → ℝ) (T : ℕ) (ht : 0 < T)
    (B : ℝ) (hB : ∀ z, J z - J θ ≤ B) :
    ∃ t < T, tableMagnitude (tableGradient J (gradientTrajectory J (1 / β) θ t)) ^ 2 ≤
      2 * β * B / T := by
  have hu : ∀ y ∈ Set.range J, y ≤ B + J θ := by
    rintro _ ⟨z,rfl⟩
    exact sub_le_iff_le_add.mp (hB z)
  have hm := tabular_ascent_minimum J β hb hs θ T ht ⟨_,hu⟩
  obtain ⟨t,ht',he⟩ := Finset.exists_mem_eq_inf'
    (nonempty_range_iff.mpr ht.ne')
    (fun i => tableMagnitude (tableGradient J (gradientTrajectory J (1/β) θ i)) ^ 2)
  rw [he] at hm
  refine ⟨t,mem_range.mp ht',hm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Nat.cast_nonneg _))⟩
  exact sub_le_iff_le_add.mpr (csSup_le (Set.range_nonempty J) hu)

theorem tabular_ascent_threshold {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (β : ℝ) (hb : 0 < β) (hs : gradientSmooth (tableObjective J) β)
    (θ : S → A → ℝ) (T : ℕ) (ht : 0 < T)
    (B : ℝ) (hB : ∀ z, J z - J θ ≤ B) (τ : ℝ) (hp : 0 < τ)
    (hn : 2 * β * B / τ^2 ≤ (T : ℝ)) :
    ∃ t < T, tableMagnitude (tableGradient J (gradientTrajectory J (1 / β) θ t)) ≤ τ := by
  obtain ⟨t,ht',he⟩ := tabular_ascent_witness J β hb hs θ T ht B hB
  have hr : 2 * β * B / T ≤ τ^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (T:ℝ))).mpr
    rw [mul_comm (τ^2)]
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mp hn
  exact ⟨t,ht',le_of_sq_le_sq (he.trans hr) hp.le⟩

end BanditRLProof.PolicyGradient
