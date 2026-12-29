import BanditRLProof.RL.TabularSoftmax
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TabularSoftmaxCanary

open BanditRLProof.PolicyGradient

def choose (s : Bool) : Bool := !s

theorem singleton_prob (θ : Unit → ℝ) : softmaxProbability θ () = 1 := by
  simpa using (action_law θ).2.2

theorem tied (x : ℝ) (a : Bool) : softmaxProbability (fun _ : Bool => x) a = 1/2 := by
  have h := (Real.exp_pos x).ne'
  simp [softmaxProbability, softmaxDenominator]
  field_simp

theorem favor_weights (s a : Bool) (n : ℕ) :
    softmaxProbability (favor choose n s) a =
      ((if a = choose s then (n:ℝ) else 0) + 1) / (n + 2) := by
  have e (b : Bool) : Real.exp (favor choose n s b) =
      (if b = choose s then (n:ℝ) else 0) + 1 := by
    unfold favor
    rw [Real.exp_log]
    split <;> positivity
  simp only [softmaxProbability, softmaxDenominator, Fintype.sum_bool, e]
  congr 1
  cases s <;> simp [choose] <;> ring

theorem both_rows :
    Tendsto (fun n : ℕ => fun s a => softmaxProbability (favor choose n s) a)
      atTop (𝓝 (fun s a => if a = choose s then (1:ℝ) else 0)) :=
  favor_limit choose

theorem in_closure :
    (fun s a => if a = choose s then (1:ℝ) else 0) ∈
      closure (Set.range (fun θ : Bool → Bool → ℝ => fun s a => softmaxProbability (θ s) a)) :=
  deterministic_in_closure choose

theorem outside_range :
    (fun s a => if a = choose s then (1:ℝ) else 0) ∉
      Set.range (fun θ : Bool → Bool → ℝ => fun s a => softmaxProbability (θ s) a) := by
  rintro ⟨θ,h⟩
  have he : softmaxProbability (θ true) true = 0 := by
    simpa [choose] using congrFun (congrFun h true) true
  exact (softmaxProbability_pos _ _).ne' he

end Tests.TabularSoftmaxCanary
