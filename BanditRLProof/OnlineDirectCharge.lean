import BanditRLProof.OnlineDirectPath

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Remark 7.28.
Test the inverse charge on the actual path for a fixed legal selection of local coefficients.
-/

open Set Finset BanditRL.OnlineConvex
open scoped InnerProductSpace

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def scalarInverseCharge (ρ : ℝ) (A g : ℕ → ℝ) (T : ℕ) : ℝ :=
  1/2 * ∑ i ∈ range T, (g i)^2 / (ρ + ∑ j ∈ range (i+1), A j)

theorem direct_pair_regret :
    comparatorRegret quarticPair Nat.cast 0 2 = 7/8 := by
  norm_num [comparatorRegret,Finset.sum_range_succ,quarticPair]

theorem direct_pair_charge :
    scalarInverseCharge (1/4) (fun i => quarticLocal i i) (fun i => quarticFeedback i i) 2 = 80/99 := by
  norm_num [scalarInverseCharge,Finset.sum_range_succ,quarticLocal,quarticFeedback]

theorem direct_pair_obstruction :
    let V := Set.Icc (-1:ℝ) (5/4)
    let ψ := fun z : ℝ => z^2/8
    let x := (Nat.cast : ℕ → ℝ)
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧ 0 ∈ V ∧
    IsLeast (ψ '' V) (ψ 0) ∧
    play V (fun _ => ψ) (fun i z => (quarticPair i z : EReal)) x 2 ∧
    (∀ i < 2, SourceProper (fun z => (quarticPair i z : EReal)) ∧ ∀ p ∈ V,
      quarticFeedback i p ∈ SourceSubdifferential (fun z => (quarticPair i z : EReal)) p ∧
      0 < quarticLocal i p ∧ ∀ y ∈ V,
        quarticPair i p + quarticFeedback i p * (y-p) + quarticLocal i p / 2 * (p-y)^2 ≤ quarticPair i y) ∧
    ψ 0 - ψ 0 + scalarInverseCharge (1/4) (fun i => quarticLocal i (x i))
      (fun i => quarticFeedback i (x i)) 2 < comparatorRegret quarticPair x 0 2 := by
  intro V ψ x
  have hu : (0:ℝ) ∈ V := by norm_num [V,Set.mem_Icc]
  refine ⟨⟨0,hu⟩,isClosed_Icc,convex_Icc _ _,hu,?_,direct_pair_play,?_,?_⟩
  · simpa [ψ,V] using quartic_initial_cost
  · exact fun i _ => ⟨(quartic_supports i).1,
      fun p _ => ⟨(quartic_supports i).2 p,quartic_selected i p⟩⟩
  · dsimp only [x]
    rw [sub_self,zero_add,direct_pair_charge,direct_pair_regret]
    norm_num

theorem model_pair_check :
    let x := fun i : ℕ => if i = 0 then (0:ℝ) else 8/9
    let m : ℕ → ℝ → ℝ := fun i (z : ℝ) => quarticFeedback i (x i) * z + quarticLocal i (x i) / 2 * (x i-z)^2
    play (Set.Icc (-1:ℝ) (5/4)) (fun _ (z : ℝ) => z^2/8) (fun i z => (m i z : EReal)) x 2 ∧
    comparatorRegret quarticPair x 0 2 = 62/81 ∧
    scalarInverseCharge (1/4) (fun i => quarticLocal i (x i)) (fun i => quarticFeedback i (x i)) 2 = 2809/3564 ∧
    comparatorRegret quarticPair x 0 2 <
      scalarInverseCharge (1/4) (fun i => quarticLocal i (x i)) (fun i => quarticFeedback i (x i)) 2 := by
  intro x m
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · refine ⟨by norm_num [x,Set.mem_Icc],fun y _ => ?_⟩
      simp only [obj,Finset.range_zero,Finset.sum_empty,add_zero,EReal.coe_le_coe_iff]
      norm_num [x]
      positivity
    · refine ⟨by norm_num [x,Set.mem_Icc],fun y hy => ?_⟩
      simp only [obj,sum_range_one,← EReal.coe_add,EReal.coe_le_coe_iff]
      simpa [x,m,add_assoc] using different_second_decisions.2.1 hy
  · norm_num [comparatorRegret,Finset.sum_range_succ,quarticPair,x]
  · norm_num [scalarInverseCharge,Finset.sum_range_succ,quarticLocal,quarticFeedback,x]
  · norm_num [comparatorRegret,scalarInverseCharge,Finset.sum_range_succ,
      quarticPair,quarticLocal,quarticFeedback,x]

end BanditRL.OnlineLearning.Leader
