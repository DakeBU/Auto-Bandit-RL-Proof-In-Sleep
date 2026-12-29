import BanditRLProof.RL.TreeOptimalValue
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.FiniteHorizonRL BanditRLProof.StageControl
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.TreeOptimalValueCanary

local instance : MeasurableSpace (PathState (Fin 2)) := ⊤
local instance : MeasurableSingletonClass (PathState (Fin 2)) := ⟨fun _ => trivial⟩

theorem one_step :
    let M := adjustedMDP (1/6) testPair 0 1
    M.optimalValueAt 0 (by decide : 0 ≤ 1) (some ⟨[],List.nodup_nil⟩) = 1 :=
  (root_scores _ _ test_separated 0 1 (by decide)).1

theorem root_gap {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)] [Nonempty A]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) (hv : separated ρ v) (k a : A)
    (ha : a ≠ k) (H : ℕ) (hh : 0 < H) :
    let M := adjustedMDP ρ v k H
    let q := M.bellmanQ (M.optimalValueAt 1 hh) (some ⟨[],List.nodup_nil⟩)
    5/6 ≤ q k - q a := by
  obtain ⟨_,hk,ha'⟩ := root_scores ρ v hv k H hh
  intro M q
  rw [show q k = 1 from hk]
  linarith only [show q a ≤ ρ from (abs_le.mp (ha' a ha)).2,hv.2.1]

theorem off_path_score :
    let M := adjustedMDP (1/6) testPair 0 3
    let s : PathState (Fin 2) := some ⟨[0],by simp⟩
    M.bellmanQ (M.optimalValueAt 2 (by decide : 2 ≤ 3)) s 1 = 1/9 := by
  intro M s
  exact ((optimal_scores _ _ test_separated 0 3 1 (by decide) s ⟨rfl,by simp⟩).2 1).trans
    backup_failure.2.2.2.2.2

theorem wrong_date :
    let M := adjustedMDP (1/6) testPair 0 2
    let s : PathState (Fin 2) := some ⟨[],List.nodup_nil⟩
    M.bellmanQ (M.optimalValueAt 2 le_rfl) s 1 = -1/2 ∧
      treeScore (1/6) testPair 0 (view s,1) = 1/6 := by
  intro M s
  have h := (adjusted_equation _ _ test_separated 2 0 0 (view s) 1 (by decide)
    ⟨rfl,List.nodup_nil⟩).2.2.mpr (.inr (.inl (by simp [s,view])))
  constructor
  · have hz : M.optimalValueAt 2 le_rfl = fun _ => 0 := M.optimalValueAt_horizon
    rw [hz]
    refine (path_backup _ _ _ _ 0 s ⟨rfl,List.nodup_nil⟩ 1 _).trans ?_
    rw [h]
    norm_num [treeMean,treeNext,view,s,decay]
    simp
  · norm_num [s,view,treeScore,BanditRLProof.FixedRegression.table,treeFeature,
      carryVec,decay,testPair,dotProduct,Fin.sum_univ_two]

end Tests.TreeOptimalValueCanary
