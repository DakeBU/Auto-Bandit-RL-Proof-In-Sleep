import BanditRLProof.OnlineLogisticSupport

/-!
Francesco Orabona, arXiv 1912.13213v10, printed p. 26, PDF p. 38.
Strict positive signed margins give an unattained infimum of zero. Zero features give a constant risk.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

theorem strict_separation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : ℕ} [NeZero N] (z : Fin N → V) (y : Fin N → ℝ) (v : V)
    (hm : ∀ i, 0 < y i * inner ℝ (z i) v) :
    Filter.Tendsto (fun r : ℝ => empirical (logisticLoss z y) (r • v)) Filter.atTop (nhds 0) ∧
    IsGLB (Set.range (empirical (logisticLoss z y))) 0 ∧
    ¬ ∃ x : V, ∀ u : V, empirical (logisticLoss z y) x ≤ empirical (logisticLoss z y) u := by
  have hpos (x : V) : 0 < empirical (logisticLoss z y) x := by
    apply div_pos _ (Nat.cast_pos.mpr (NeZero.pos N))
    apply Finset.sum_pos (s := univ) _ univ_nonempty
    intro i _
    exact Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))
  have hlim (i : Fin N) : Filter.Tendsto (fun r : ℝ => logisticLoss z y (r • v) i)
      Filter.atTop (nhds 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (hm i)))
    have he := (h.const_add 1).log (by norm_num)
    simpa [logisticLoss, inner_smul_right, Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using he
  have ht : Filter.Tendsto (fun r : ℝ => empirical (logisticLoss z y) (r • v))
      Filter.atTop (nhds 0) := by
    simpa [empirical] using
      (tendsto_finset_sum univ (fun i _ => hlim i)).div_const (N : ℝ)
  have hglb : IsGLB (Set.range (empirical (logisticLoss z y))) 0 := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact (hpos x).le
    · intro b hb
      exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
        (Filter.Eventually.of_forall (fun r => hb (Set.mem_range_self (r • v))))
  refine ⟨ht, hglb, ?_⟩
  rintro ⟨x, hx⟩
  apply (hpos x).not_ge
  apply hglb.2
  rintro _ ⟨u, rfl⟩
  exact hx u

theorem logistic_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : ℕ} [NeZero N] (z : Fin N → V) (y : Fin N → ℝ) (hz : ∀ i, ‖z i‖ ≤ 0) :
    ∀ x, empirical (logisticLoss z y) x = Real.log 2 := by
  intro x
  have hh (i : Fin N) : z i = 0 := norm_le_zero_iff.mp (hz i)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [empirical, logisticLoss, hh, one_add_one_eq_two]
  field_simp

end BanditRL.OnlineTraining
