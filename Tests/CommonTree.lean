import BanditRLProof.RL.CommonTree
open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.CommonTreeCanary

theorem set_probe {A : Type*} [DecidableEq A] (S : Finset A) (H : ℕ)
    (hne : S.Nonempty) (hsize : S.card ≤ H) :
    ∃ (s : List A) (a : A), s.length < H ∧ listed s.length (some s) ∧ a ∉ s ∧
      ∀ k, completeNext k (some s) a = none ↔ k ∈ S := by
  obtain ⟨a,ha⟩ := hne
  let s := (S.erase a).toList
  have hn : a ∉ s := by simp [s]
  refine ⟨s,a,?_,⟨rfl,Finset.nodup_toList _⟩,hn,?_⟩
  · have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    simp only [s,Finset.length_toList,Finset.card_erase_of_mem ha]
    omega
  · intro k
    rw [stopping_test k a s hn]
    by_cases h : k = a
    · simp [h,ha]
    · simp [s,h]

theorem stop_changed :
    treeNext (0 : Fin 2) (some [0]) 1 = some [1,0] ∧
      completeNext (0 : Fin 2) (some [0]) 1 = none := by
  norm_num [treeNext,completeNext]

theorem unchanged_root {A : Type*} [DecidableEq A] (k a : A) :
    completeNext k (some []) a = treeNext k (some []) a := by
  simp [completeNext]

theorem safe_repeat :
    completeMean (1/6) testPair 1 3 1 (some [0]) 0 = 0 := by
  norm_num [completeMean,treeMean,treeNext,repeated_score]

end Tests.CommonTreeCanary
