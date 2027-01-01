import BanditRLProof.RL.OfflineEvaluation
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
namespace Tests.EvalCanary

/-- Decoupling the state estimate from the fitted action values invalidates the residual test. -/
theorem detached :
  ¬ (∀ {S A : Type} [MeasurableSpace S] [MeasurableSpace A] (M : Model S A)
    (H d : ℕ) (φ : S × A → Fin d → ℝ)
    (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (w : ℕ → Fin d → ℝ) (V : ℕ → S → ℝ) (η : ℝ),
    0 < H → 0 < d → Measurable φ → 0 ≤ η → (∀ h ≤ H, Measurable (V h)) →
    (∀ y, V H y = 0) →
    (∀ h < H, ∀ z, |table φ (w h) z - backup (M.P h) (M.r h) (V (h+1)) z| ≤ η) →
    ∀ q y, |runV (reverseData M H) (dated H f hf) H q y - V 0 y| ≤ (H:ℝ)*η) := by
  let M : Model Unit Unit :=
    { P := fun _ => Kernel.deterministic Prod.fst measurable_fst
      prob := fun _ => inferInstance
      r := fun _ _ => 0
      meas := fun _ => measurable_const
      bounds := fun _ _ => by simp }
  intro hall
  specialize hall M 1 1 (fun _ => 1) (fun _ _ => ()) (fun _ => measurable_const)
    (fun _ => 0) (fun h _ => if h = 0 then 1 else 0) 0
    (by decide) (by decide) measurable_const le_rfl (fun _ _ => measurable_const)
    (by simp) (by
      intro h hh z
      have : h = 0 := by omega
      subst h
      simp [table,backup,M]) (fun _ => Sum.inl ()) ()
  norm_num [runV,runQ,reverseData,M] at hall

/-- An arbitrary action at the terminal date cannot change a regression target. -/
theorem terminal_irrelevant {S A : Type*} {d : ℕ} (H : ℕ)
    (φ : S × A → Fin d → ℝ) (f g : ℕ → S → A) (u v : Fin d → ℝ) :
    policyRead H φ f H u = policyRead H φ g H v := by
  funext y
  simp [policyRead]

end Tests.EvalCanary
