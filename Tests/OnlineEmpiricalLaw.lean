import BanditRLProof.OnlineEmpiricalLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineEmpiricalLawCanary

open BanditRL.OnlineSampling

abbrev bit := Fin 2
def bitReal (i : bit) : ℝ := i.val
def duplicate (j : Fin 3) : bit := if j = 2 then 1 else 0
def flipBit : Equiv.Perm bit := Equiv.swap 0 1

theorem duplicate_weight :
    (∫ x, bitReal x ∂dataLaw duplicate) = 1/3 := by
  rw [(data_integral duplicate bitReal (measurable_of_countable _)).2]
  norm_num [Fin.sum_univ_succ, duplicate, bitReal]

theorem duplicate_loss :
    (∫ x, (bitReal x - 1)^2 ∂dataLaw duplicate) = 2/3 := by
  rw [(data_integral duplicate (fun x => (bitReal x - 1)^2)
    (measurable_of_countable _)).2]
  norm_num [Fin.sum_univ_succ, duplicate, bitReal]

theorem duplicate_pair :
    MeasurePreserving (fun (a : bit → Fin 3) (i : bit) => duplicate (a i))
      (Measure.pi (fun _ : bit => (PMF.uniformOfFintype (Fin 3)).toMeasure))
      (Measure.pi (fun _ : bit => dataLaw duplicate)) :=
  replacement_product _ _

theorem swap_loss (u : ℝ) :
    (∑ i : bit, (u - bitReal (flipBit i))^2) = u^2 + (u-1)^2 := by
  refine (fixed_order id (fun i => (u - bitReal i)^2) flipBit).trans ?_
  norm_num [bit, bitReal, Fin.sum_univ_two]

def bothOne (x y : bit) : ℝ := if x = 1 ∧ y = 1 then 1 else 0

theorem shuffle_fixed (σ : Equiv.Perm bit) : bothOne (σ 0) (σ 1) = 0 := by
  have hn : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  exact if_neg (fun h => hn (h.1.trans h.2.symm))

theorem replace_fixed :
    (∑ i : bit, ∑ j : bit, bothOne i j) / 4 = 1/4 := by
  simp only [bit, Fin.sum_univ_two]
  norm_num [bothOne]

end Tests.OnlineEmpiricalLawCanary
