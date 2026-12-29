import BanditRLProof.RL.LinUCBRule

open MeasureTheory Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB

namespace Tests.LinUCBRuleCanary

theorem empty_fit {d : ℕ} (l : ℝ) (hl : 0 < l) (x : ℕ → Fin d → ℝ) (r : ℕ → ℝ) :
    ∀ v, ridgeLoss l x r 0 0 ≤ ridgeLoss l x r 0 v := by
  apply ((unique_ridge l x r 0 hl).2 0).mpr
  have h : finiteHorizonResponseVector (fun i (_ : Unit) => x i)
      (fun i (_ : Unit) => r i) 0 () = 0 := by
    ext j; simp [finiteHorizonResponseVector]
  simp [finiteHorizonRidgeEstimate,h]

theorem interval_choice (u : ℝ) :
    ∃ a ∈ Set.Icc (0 : Fin 1 → ℝ) 1,
      IsMaxOn (optimisticScore ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ 0) 1 (Real.sqrt u))
        (Set.Icc 0 1) a :=
  maximum_exists _ isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one) 1 0 u

theorem first_two (D : Set (Fin 2 → ℝ)) (hc : IsCompact D) (hn : D.Nonempty) :
    ∃ p : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → Fin 2 → ℝ,
      (∀ f, follows D 1 (fun _ => 1) (p f) (fun t => f t (p f t))) ∧
      p (fun _ _ => 0) 1 = p (fun t _ => t) 1 := by
  obtain ⟨p,ha,hp⟩ := causal_policy D hc hn 1 (fun _ => 1) (by norm_num) (fun _ => zero_le_one)
  refine ⟨p,ha,hp _ _ _ ?_⟩
  intro i hi
  have : i = 0 := by omega
  simp [this]

end Tests.LinUCBRuleCanary
