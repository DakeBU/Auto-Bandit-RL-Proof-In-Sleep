import BanditRLProof.OnlineExpertTransfer
import Tests.OnlineExpertVertex
import Tests.OnlineExpertLaw

namespace Tests.OnlineExpertTransferCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineLearning BanditRL.OnlineExperts
open Tests.OnlineExpertVertexCanary
open Tests.OnlineExpertLawCanary

local notation "Uniform" => (![1/2,1/2] : Fin 2 → ℝ)
local notation "Actions" => (fun (t : ℕ) (_ : Fin t → Fin 2 → ℝ) => Uniform)
local notation "After" => (fun (t : ℕ) (h : Fin t → Fin 2) (j : Fin 2) =>
  dite (0 < t) (fun ht => ite (j = 0) (0:ℝ) (ite (h (Fin.mk 0 ht) = 0) 1 3)) (fun _ => 0))
local notation "Charges" => (fun (t : ℕ) (h : Fin t → Fin 2) (j : Fin 2) => After t h j - After t h 0)
local notation "Strategy" => (expertMix Actions After)

theorem uniform_valid : Uniform ∈ nonnegativeMassSimplex 2 1 := by
  constructor
  · intro j
    fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_two]

theorem high_path : expertBill Charges 2 (fun _ => 1) = 3 := by
  rw [expert_bill_sum Charges (fun _ => 1)]
  norm_num [sum_range_succ]

theorem low_path : expertBill Charges 2 (fun _ => 0) = 0 := by
  rw [expert_bill_sum Charges (fun _ => 0)]
  norm_num

theorem path_switch (h : Fin 1 → Fin 2) :
    After 1 h 1 = if h 0 = 0 then 1 else 3 := by
  norm_num

theorem zero_conditional_mean (T : ℕ) :
    (∑ a, expertWeight Strategy T a *
      expertBill (fun _ _ j => if j = 0 then 1 else -1) T a) =
    ∑ a, expertWeight Strategy T a * expertBill (fun _ _ _ => 0) T a := by
  apply expert_equal _ _ _ (fun _ _ _ => uniform_valid)
  intro t _ h
  norm_num [expertMix,Fin.sum_univ_two]

theorem mean_one :
    (∑ a, expertWeight Strategy 2 a * expertBill Charges 2 a) = 1 := by
  rw [expert_randomized Actions After (T:=2) (fun _ _ _ => uniform_valid) 0]
  rw [expert_split Strategy 1,expert_split Strategy 0]
  have two (f : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ) (a : Fin 2 → Fin 2) :
      expertBill f 2 a = 0 + f 0 (Fin.init (Fin.init a)) (a 0) + f 1 (Fin.init a) (a 1) := rfl
  simp only [two]
  norm_num [expertWeight,expertMix,Fin.sum_univ_two,Fin.snoc,Fin.init]

theorem all_paths_bound :
    (∑ a, expertWeight Strategy 2 a * expertBill Charges 2 a) ≤ 3/2 := by
  apply expert_transfer Actions After (T:=2) (fun _ _ _ => uniform_valid) 0
  intro a
  have two (f : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ) (a : Fin 2 → Fin 2) :
      expertBill f 2 a = 0 + f 0 (Fin.init (Fin.init a)) (a 0) + f 1 (Fin.init a) (a 1) := rfl
  rw [two]
  norm_num [expertMix,Fin.sum_univ_two,Fin.init]
  split <;> norm_num

end Tests.OnlineExpertTransferCanary
