import BanditRLProof.OnlineScalarCeilings
import Tests.OnlineAsymptoticWindow
import Mathlib.Tactic

open Filter BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineScalarCeilingsCanary

open BanditRL.OnlineLower Tests.OnlineAsymptoticWindowCanary

theorem all_zero (n : ℕ) (b : ℝ) (hb : b ∈ scalarCeilings n 1 2 1) : 0 ≤ b := by
  obtain ⟨P,hP⟩ := hb
  have h := (hP (fun _ => 0) (by simp)).2 (-1) (by norm_num)
  rw [real_regret_sum] at h
  simpa using h

theorem empty : 0 ∈ scalarCeilings 0 1 2 1 := by
  refine ⟨fun _ _ => 0, ?_⟩
  intro g _
  simp [real_regret_sum]

theorem empty_value : scalarValue 0 1 2 1 = 0 := by
  have h := all_zero 0
  exact le_antisymm (csInf_le ⟨0,fun b hb => h b hb⟩ empty)
    (le_csInf ⟨_,empty⟩ h)

theorem odd_budget :
    tunedRate 3 1 2 1 ∈ scalarCeilings 3 1 2 1 :=
  ceiling_attainable 3 (by decide) 1 2 1 (by norm_num) (by norm_num) (by norm_num)

theorem both_signs :
    ∃ P : LinearPolicy (E := ℝ), ∀ g : ℕ → ℝ, (∀ i < 3, ‖g i‖ ≤ 2) →
      linearCost P g 0 3 ≤ 1 ∧ linearCost P g 1 3 ≤ tunedRate 3 1 2 1 ∧
        linearCost P g (-1) 3 ≤ tunedRate 3 1 2 1 := by
  obtain ⟨P,hP⟩ := odd_budget
  exact ⟨P,fun g hg => ⟨(hP g hg).1,(hP g hg).2 1 (by norm_num),
    (hP g hg).2 (-1) (by norm_num)⟩⟩

theorem prices_ordered (n : ℕ) (hn : 1 < n) (hev : Even n)
    (ha : 1 ≤ biasLevel n 1 2 1) (hu : biasLevel n 1 2 1 ≤ Real.sqrt n/2) :
    unconstrainedRate n 1 2 1 ≤ tunedRate n 1 2 1 :=
  ceiling_floor n hev 1 2 1 (by norm_num) (by norm_num) (by norm_num) ha hu _
    (ceiling_attainable n hn 1 2 1 (by norm_num) (by norm_num) (by norm_num))

end Tests.OnlineScalarCeilingsCanary
