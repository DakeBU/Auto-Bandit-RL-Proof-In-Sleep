import BanditRLProof.RL.TreeBackup
open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.TreeBackupCanary

theorem root_live {A : Type*} (k : A) : live k 0 (some []) := by
  simp [live]

theorem hidden_stop :
    treeNext (0 : Fin 2) (some []) 0 = none ∧
      treeNext (1 : Fin 2) (some []) 0 = some [0] := by
  norm_num [treeNext]

theorem legal_off_path :
    ([0] : List (Fin 2)).Nodup ∧ ¬live (0 : Fin 2) 1 (some [0]) ∧
      live (1 : Fin 2) 1 (some [0]) := by
  norm_num [live]

theorem last_layer {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k a : A) (h : ℕ) (s : Option (List A)) :
    treeBackup ρ v k (h+1) h s a = treeScore ρ v k (s,a) := by
  simp [treeBackup,treeMean]

end Tests.TreeBackupCanary
