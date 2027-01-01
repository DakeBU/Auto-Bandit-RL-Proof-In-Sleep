import BanditRLProof.RL.TreeExposure
open Finset
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.TreeExposureCanary

theorem twice_zero :
    hits (0 : Fin 2) 1 0 = 2 ∧ hits (0 : Fin 2) 1 1 = 1 := by decide

theorem final_decoder (k : Fin 2) :
    retry 0 1 (treeNext k (some [1]) 0) = k := by
  fin_cases k <;> decide

theorem cutoff_boundary :
    exposed 2 (some [0]) (1 : Fin 2) = {1} ∧
    exposed 3 (some [0]) (1 : Fin 2) = {0,1} := by decide

theorem constant_query {A : Type*} [DecidableEq A] (a : A) (H : ℕ) :
    exposed H none a = {a} := by
  simp [exposed]

end Tests.TreeExposureCanary
