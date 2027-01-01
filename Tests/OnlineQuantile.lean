import BanditRLProof.OnlineQuantile
open Finset BanditRL.OnlineLearning BanditRL.OnlineEntropy.KLBoundary BanditRL.OnlineExperts
noncomputable section
namespace Tests.QuantCanary

def losses (_ : ℕ) : Fin 4 → ℝ := fun i => if i.val = 0 then 0 else if i.val = 3 then 6 else 2
def play (_ : ℕ) := uniformLaw 4
def order : Equiv.Perm (Fin 4) := Equiv.refl _

theorem rounded_tie :
    Monotone (totalLoss losses 1 ∘ order) ∧
    ⌈(3/8 : ℝ) * 4⌉₊ = 2 ∧
    rankRegret losses play 1 order 1 = 1/2 ∧
    rankRegret losses play 1 order 2 = 1/2 ∧
    comparatorRegret (expertLoss losses) play (prefixLaw order 1) 1 = 3/2 ∧
    finiteKL (prefixLaw order 1) (uniformLaw 4) = Real.log 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i <;> norm_num [Function.comp,totalLoss,losses,order]
  · rw [Nat.ceil_eq_iff (by decide)]
    norm_num
  · norm_num [rankRegret,totalLoss,order,losses,expertLoss,play,uniformLaw,Fin.sum_univ_succ]
  · norm_num [rankRegret,totalLoss,order,losses,expertLoss,play,uniformLaw,Fin.sum_univ_succ]
  · have law : prefixLaw order 1 = ![1/2,1/2,0,0] := by
      funext i
      fin_cases i <;> norm_num [prefixLaw,prefixSet,order,Finset.mem_map] <;> decide
    rw [law]
    norm_num [comparatorRegret,expertLoss,losses,play,uniformLaw,Fin.sum_univ_succ]
  · rw [prefix_KL]
    norm_num

theorem ends (σ : Equiv.Perm (Fin 4)) :
    finiteKL (prefixLaw σ 0) (uniformLaw 4) = Real.log 4 ∧
    finiteKL (prefixLaw σ 3) (uniformLaw 4) = 0 := by
  rw [prefix_KL,prefix_KL]
  norm_num

#print axioms rounded_tie
#print axioms ends
end Tests.QuantCanary
