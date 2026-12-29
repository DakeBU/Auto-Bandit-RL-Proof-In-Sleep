import BanditRLProof.RL.GenerativeSampling
import BanditRLProof.RL.EmpiricalDeviation

open MeasureTheory ProbabilityTheory Finset BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.SampleCanary

def shared (_ : Bool × Unit) (i : Fin 100) (ω : Fin 100 → Bool) := ω i
def model : Kernel (Bool × Unit) Bool := Kernel.const _ fairBit
instance : IsMarkovKernel model := by unfold model; infer_instance
def reward (x : Bool × Unit) : ℝ := if x.1 then 1 else 0

theorem same_draws :
    ∃ E : Set (Fin 100 → Bool), MeasurableSet E ∧ 3/4 ≤ bitSample.real E ∧
    (fun _ => true) ∉ E ∧ ∀ ω ∈ E,
      closeRows model (sampledKernel shared ω) (3/8) ∧
      ‖topQ (sampledKernel shared ω) reward (1/2) - topQ model reward (1/2)‖ ≤ 3/2 := by
  have hn : 2 * (Fintype.card Bool : ℝ) *
      Real.log (2 * Fintype.card Bool * Fintype.card Unit / (1/4)) /
      ((1-1/2)^4 * (3/2)^2) ≤ (↑(100:ℕ) : ℝ) := by
    rw [show (2 * (Fintype.card Bool:ℝ) * Fintype.card Unit / (1/4)) = 2^4 by norm_num,
      Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  have hi := bit_results.2.2.1
  have hl := bit_results.2.2.2.1
  obtain ⟨hf,E,he,hp,h⟩ := sample_results bitSample model shared reward (1/2) (3/2) (1/4)
    (fun _ i => measurable_pi_apply i) (fun _ => hi)
    (fun x i => by rw [model,Kernel.const_apply]; exact hl i)
    hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn
  norm_num at hp
  refine ⟨E,he,by linarith,?_,?_⟩
  · intro hw
    have ht := (h _ hw).1 (false,())
    simp only [model,Kernel.const_apply,Fintype.sum_bool,fair_mass,hf,shared] at ht
    norm_num at ht
  · intro ω hω
    refine ⟨?_,(h ω hω).2.2.1⟩
    rw [show (3:ℝ)/8 = (1-1/2)^2 * (3/2) by norm_num]
    exact (h ω hω).1

end Tests.SampleCanary
end
