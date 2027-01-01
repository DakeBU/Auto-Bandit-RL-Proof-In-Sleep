import BanditRLProof.OnlineExponentialLoss
import Tests.OnlineFixedExponential
import Tests.OnlineExponentialPath

namespace Tests.OnlineExponentialLossCanary

open Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit BanditRL.OnlineEntropy.KLBoundary
open Tests.OnlineFixedExponentialCanary
open Tests.OnlineExponentialPathCanary

local notation "TwoLoss" => (fun (_ : ℕ) (x : Fin 2 → ℝ) => Real.log 3 * x 1)
local notation "TwoCost" => (fun _ : ℕ => (![0,Real.log 3] : Fin 2 → ℝ))
local notation "TwoPlay" => (egPredict (fun _ => (1:ℝ)⁻¹) TwoCost)
local notation "FirstVertex" => (![1,0] : Fin 2 → ℝ)

theorem vertex_mem : FirstVertex ∈ nonnegativeMassSimplex 2 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

theorem vertex_linear :
    (∑ t ∈ range 2, (TwoLoss t (TwoPlay t) - TwoLoss t FirstVertex)) ≤
      ∑ t ∈ range 2, ∑ j, TwoCost t j * (TwoPlay t j - FirstVertex j) :=
  eg_run_linear price_run _ vertex_mem

theorem actual_cost :
    3/4 * Real.log 3 ≤ Real.log 2 + 3/8 * (Real.log 3) ^ 2 := by
  have hn : ∀ t < 2, ∀ j, 0 ≤ TwoCost t j := by
    intro t _ j
    fin_cases j <;> norm_num [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  have h := eg_run_weighted price_run hn _ vertex_mem
  have h0 : TwoPlay 0 1 = 1/2 := by simpa using eg_fixed_initial 1 TwoCost 1
  have h1 : TwoPlay 1 1 = 1/4 := one_tilt.2
  norm_num at h0 h1
  norm_num [Finset.sum_range_succ,Fin.sum_univ_two,h0,h1] at h
  linarith only [h]

theorem no_loss {d : ℕ} [NeZero d] (g : ℕ → Fin d → ℝ)
    (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    0 ≤ Real.log d := by
  have run : egRun 1 (fun _ _ => 4) (fun _ _ => 1 / (d : ℝ)) g 0 :=
    ⟨by norm_num,fun _ => rfl,by simp⟩
  simpa only [range_zero,sum_empty,div_one,mul_zero,add_zero] using
    eg_run_weighted run (fun t ht => by omega) u hu

theorem compare_weighted :
    (∑ j, TwoCost 1 j ^ 2 * TwoPlay 1 j) ≤ (Real.log 3) ^ 2 := by
  have he := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  apply eg_run_square price_run 1 (by decide)
  intro j
  fin_cases j <;> norm_num [abs_of_nonneg he,he]

local notation "SignedCost" => (fun (_ : ℕ) (i : Fin 8) => ite (i = 0) (-7:ℝ) 0)
local notation "SignedPlay" => (egPredict (fun _ => (1:ℝ)⁻¹) SignedCost)
local notation "SignedLoss" => (fun (_ : ℕ) (x : Fin 8 → ℝ) => -7 * x 0)
local notation "SignedVertex" => (fun i : Fin 8 => ite (i = 0) (1:ℝ) 0)

theorem signed_run : egRun 1 SignedLoss SignedPlay SignedCost 1 := by
  refine ⟨by norm_num,eg_fixed_initial _ _,fun t _ =>
    ⟨(eg_mass _ _ t).1,?_,eg_fixed_step _ _ t⟩⟩
  intro u _
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  linarith

theorem signed_failure :
    egRun 1 SignedLoss SignedPlay SignedCost 1 ∧
    SignedVertex ∈ nonnegativeMassSimplex 8 1 ∧
    ¬ ((∑ t ∈ range 1, (SignedLoss t (SignedPlay t) - SignedLoss t SignedVertex)) ≤
      Real.log 8 / 1 + 1 / 2 * ∑ t ∈ range 1, ∑ j, SignedCost t j ^ 2 * SignedPlay t j) := by
  refine ⟨signed_run,⟨fun i => by dsimp; split <;> norm_num,by simp⟩,?_⟩
  have h : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num,Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num
    linarith
  simp only [sum_range_one,eg_fixed_initial,ite_pow,zero_pow (by decide : 2 ≠ 0),
    ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  norm_num
  linarith

end Tests.OnlineExponentialLossCanary
