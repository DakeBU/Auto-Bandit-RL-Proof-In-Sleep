import BanditRLProof.RL.ScalarCutoff
import Mathlib.Tactic

/-!
Fixed scalar prior in the model of Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Round the square root of the horizon without changing the number of observations.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def rootIndex (n : ℕ) : ℕ := ⌊Real.sqrt n⌋₊

def scaledEnvelope (a δ : ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  δ/2 + 2/k + 8/(2500*δ)*errorCharge k (2500*δ*|m*a|)

theorem root_span (n : ℕ) (hn : 0 < n) :
    0 < rootIndex n ∧ (rootIndex n : ℝ) ≤ Real.sqrt n ∧
      (n:ℝ) ≤ 4*(rootIndex n : ℝ)^2 := by
  have hone : (1:ℝ) ≤ Real.sqrt n := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt hn'
  have hk : 1 ≤ rootIndex n := Nat.le_floor (by simpa using hone)
  have hk' : (1:ℝ) ≤ rootIndex n := by exact_mod_cast hk
  have hlt : Real.sqrt n < (rootIndex n:ℝ)+1 := Nat.lt_floor_add_one _
  have hcap : Real.sqrt n ≤ 2*(rootIndex n:ℝ) := by linarith
  refine ⟨hk,Nat.floor_le (Real.sqrt_nonneg _),?_⟩
  have hsq := (Real.sqrt_le_iff.mp hcap).2
  linarith

theorem root_diverges : Tendsto rootIndex atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem rescaled_path (a δ m : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    2*((δ/4 * (rootIndex n : ℝ))+1)+n*(2*|m*a| *Real.exp (-|m*a| *(δ/4 * (rootIndex n : ℝ)))) ≤
      (rootIndex n : ℝ)*scaledEnvelope a δ (rootIndex n) m := by
  obtain ⟨hk,_,hc⟩ := root_span n hn
  have hp : (0:ℝ) < rootIndex n := by positivity
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity)))
  unfold scaledEnvelope errorCharge
  rw [show -((rootIndex n:ℝ)*(2500*δ*|m*a|)/10000) =
    -|m*a| *(δ/4*(rootIndex n:ℝ)) by ring]
  field_simp
  exact le_of_eq (by ring)

end BanditRLProof.RL.FixedPrior
