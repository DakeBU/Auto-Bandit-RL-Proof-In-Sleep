import BanditRLProof.RL.TableTransition
import Tests.ProductSelection
import Tests.VisitAddress
import Tests.TableHistory

namespace Tests.TableTransitionCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ProductSelectionCanary
open Tests.VisitAddressCanary
open Tests.TableHistoryCanary

theorem first_step_query (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π)
    (f : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → Fin 1 → ℝ)
    (hf : ∀ ω v, pastAgrees 1 (0 : Fin 1).val (x ω) (a ω) (x v) (a v) →
      (∀ l < 1, π ω (0 : Fin 1).val l = π v (0 : Fin 1).val l) →
      (∀ j < (0 : Fin 1).val, x ω (0 : Fin 1).val j = x v (0 : Fin 1).val j ∧ a ω (0 : Fin 1).val j = a v (0 : Fin 1).val j ∧
      x ω (0 : Fin 1).val (j+1) = x v (0 : Fin 1).val (j+1)) →
      x ω (0 : Fin 1).val (0 : Fin 1).val = x v (0 : Fin 1).val (0 : Fin 1).val ∧ a ω (0 : Fin 1).val (0 : Fin 1).val = a v (0 : Fin 1).val (0 : Fin 1).val → f ω = f v) :
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    (∫ ω, f ω (x ω (0 : Fin 1).val ((0 : Fin 1).val+1)) ∂μ) =
      ∫ ω, ∫ z, f ω z ∂M.P (0 : Fin 1).val (x ω (0 : Fin 1).val (0 : Fin 1).val,a ω (0 : Fin 1).val (0 : Fin 1).val) ∂μ := by
  exact history_transition M s₀ x a π hr 0 0 f hf

theorem later_step_query (M : Model (Fin 2) (Fin 3)) (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π)
    (f : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → Fin 2 → ℝ)
    (hf : ∀ ω v, pastAgrees 3 (3 : Fin 4).val (x ω) (a ω) (x v) (a v) →
      (∀ l < 3, π ω (3 : Fin 4).val l = π v (3 : Fin 4).val l) →
      (∀ j < (2 : Fin 3).val, x ω (3 : Fin 4).val j = x v (3 : Fin 4).val j ∧ a ω (3 : Fin 4).val j = a v (3 : Fin 4).val j ∧
      x ω (3 : Fin 4).val (j+1) = x v (3 : Fin 4).val (j+1)) →
      x ω (3 : Fin 4).val (2 : Fin 3).val = x v (3 : Fin 4).val (2 : Fin 3).val ∧ a ω (3 : Fin 4).val (2 : Fin 3).val = a v (3 : Fin 4).val (2 : Fin 3).val → f ω = f v) :
    let μ := Measure.pi (fun i : Fin 3 × (Fin 2 × Fin 3) × Fin 4 => M.P i.1.val i.2.1)
    (∫ ω, f ω (x ω (3 : Fin 4).val ((2 : Fin 3).val+1)) ∂μ) =
      ∫ ω, ∫ z, f ω z ∂M.P (2 : Fin 3).val (x ω (3 : Fin 4).val (2 : Fin 3).val,a ω (3 : Fin 4).val (2 : Fin 3).val) ∂μ := by
  exact history_transition M s₀ x a π hr 3 2 f hf

theorem first_online_query (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π) :
    followsModel (Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)) M s₀ 1 1 x a π := by
  exact product_follows_model M s₀ x a π hr

theorem later_online_query (M : Model (Fin 2) (Fin 3)) (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π) :
    followsModel (Measure.pi (fun i : Fin 3 × (Fin 2 × Fin 3) × Fin 4 => M.P i.1.val i.2.1)) M s₀ 3 4 x a π := by
  exact product_follows_model M s₀ x a π hr

theorem first_joint_query (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π) :
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    let X := fun (h : ℕ) (p : Fin 1 × Fin 1) (i : ℕ) (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) =>
      if hh : h < 1 then (if hi : i < 1 then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀
    followsModel μ M s₀ 1 1 x a π ∧
    (∀ h < 1, ∀ p i, i < 1 → Measurable (X h p i)) ∧
    (∀ h < 1, ∀ p n, 0 < n → n ≤ 1 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ) ∧
    (∀ h < 1, ∀ p i, i < 1 → μ.map (X h p i) = M.P h p) ∧
    ∀ ω, readsRows 1 1 (fun j u i => X j u i ω) (x ω) (a ω) := by
  exact product_experiment M s₀ x a π hr

theorem later_joint_query (M : Model (Fin 2) (Fin 3)) (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π) :
    let μ := Measure.pi (fun i : Fin 3 × (Fin 2 × Fin 3) × Fin 4 => M.P i.1.val i.2.1)
    let X := fun (h : ℕ) (p : Fin 2 × Fin 3) (i : ℕ) (ω : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2)) =>
      if hh : h < 3 then (if hi : i < 4 then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀
    followsModel μ M s₀ 3 4 x a π ∧
    (∀ h < 3, ∀ p i, i < 4 → Measurable (X h p i)) ∧
    (∀ h < 3, ∀ p n, 0 < n → n ≤ 4 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ) ∧
    (∀ h < 3, ∀ p i, i < 4 → μ.map (X h p i) = M.P h p) ∧
    ∀ ω, readsRows 3 4 (fun j u i => X j u i ω) (x ω) (a ω) := by
  exact product_experiment M s₀ x a π hr

end Tests.TableTransitionCanary
