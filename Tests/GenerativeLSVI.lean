import BanditRLProof.RL.GenerativeLSVI
open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
namespace Tests.LsviCanary
noncomputable section

def chain : Model (Fin 3) Unit where
  P _ := Kernel.deterministic Prod.fst measurable_fst
  prob _ := inferInstance
  r _ _ := 0
  meas _ := measurable_const
  bounds _ _ := by simp

def affine (z : Fin 3 × Unit) : Fin 2 → ℝ := ![1,z.1.val]

theorem unchanged (w : Fin 2 → ℝ) (h : ℕ) (z : Fin 3 × Unit) :
    backup (chain.P h) (chain.r h) (envelope (table affine w)) z = w ⬝ᵥ affine z := by
  rcases z with ⟨i,⟨⟩⟩
  simp [backup,chain,Kernel.deterministic_apply,envelope,table]

theorem complete (H : ℕ) : closedBackups chain H affine := by
  intro h _ w
  exact ⟨w,fun z => (unchanged w h z).symm⟩

theorem clipped :
    ¬ ∃ u : Fin 2 → ℝ, ∀ z, u ⬝ᵥ affine z =
      backup (chain.P 0) (chain.r 0)
        (fun y => min 1 (envelope (table affine ![0,1]) y)) z := by
  rintro ⟨u,hu⟩
  have h0 := hu (0,())
  have h1 := hu (1,())
  have h2 := hu (2,())
  norm_num [affine,backup,chain,Kernel.deterministic_apply,envelope,table,dotProduct,
    Fin.sum_univ_two] at h0 h1 h2
  linarith

end
end Tests.LsviCanary
