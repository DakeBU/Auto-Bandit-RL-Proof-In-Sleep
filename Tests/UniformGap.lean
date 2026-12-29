import BanditRLProof.RL.UniformGap

open scoped ENNReal
open BanditRLProof.RL.Covering

namespace Tests.UniformGapCanary

theorem infinite_actions (f g : ℕ → ℝ) :
    uniformGap f g ≤ ⨆ i : ℕ, uniformGap (fun s => f s - |(i:ℝ)-s|)
      (fun s => g s - |(i:ℝ)-s|) := by
  have hm (v : ℕ → ℝ) (s : ℕ) :
      IsGreatest (Set.range fun i : ℕ => v s - |(i:ℝ)-s|) (v s) := by
    refine ⟨⟨s,by simp⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact sub_le_self _ (abs_nonneg _)
  exact (uniform_contractions (fun i s : ℕ => f s - |(i:ℝ)-s|)
    (fun i s => g s - |(i:ℝ)-s|) f g).1 (hm f) (hm g)

theorem clip_alone (f g : ℝ → ℝ) :
    uniformGap (fun s => min 1 (max 0 (f s))) (fun s => min 1 (max 0 (g s))) ≤
      uniformGap f g :=
  (uniform_contractions (fun _ : Empty => f) (fun _ => g) f g).2 1 one_pos

end Tests.UniformGapCanary
