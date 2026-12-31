import BanditRLProof.OnlineExpertLaw
import Tests.OnlineExpertVertex

namespace Tests.OnlineExpertLawCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineLearning BanditRL.OnlineExperts
open Tests.OnlineExpertVertexCanary

local notation "Quarter" => (![1/4,3/4] : Fin 2 → ℝ)
local notation "Stationary" => (fun (t : ℕ) (_ : Fin t → Fin 2) => Quarter)

theorem starts_before_fees (A : (t : ℕ) → (Fin t → Fin 2 → ℝ) → Fin 2 → ℝ)
    (g b : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ) (h : Fin 0 → Fin 2) :
    expertMix A g 0 h = expertMix A b 0 h :=
  expert_causal _ _ _ _ _ (fun _ ht => by omega)

theorem single_mass :
    expertWeight Stationary 1 (fun _ => 1) = 3/4 := by
  norm_num [expertWeight]

theorem two_weights :
    (∑ a, expertWeight Stationary 2 a * (if a 0 = a 1 then 1 else 0)) = 5/8 := by
  rw [expert_split Stationary 1]
  rw [expert_split Stationary 0]
  norm_num [Fin.sum_univ_two,expertWeight,Fin.snoc]

theorem long_mass (T : ℕ) :
    ∑ a, expertWeight Stationary T a = 1 :=
  (expert_law Stationary (T:=T) (fun _ _ _ => bias_is_probability)).2

theorem unreachable :
    let x := fun (t : ℕ) (_ : Fin t → Fin 2) => massSimplexVertex 1 (0 : Fin 2)
    expertWeight x 2 (fun _ => 1) = 0 := by
  dsimp only
  change _ * massSimplexVertex 1 (0 : Fin 2) 1 = (0 : ℝ)
  norm_num [massSimplexVertex,Pi.single_apply]

theorem empty_distribution (x : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℝ) :
    (∀ h, 0 ≤ expertWeight x 0 h) ∧ ∑ h, expertWeight x 0 h = 1 :=
  expert_law x (fun _ ht => by omega)

end Tests.OnlineExpertLawCanary
