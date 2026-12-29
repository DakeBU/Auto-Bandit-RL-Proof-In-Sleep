import BanditRLProof.RL.PayingProbe

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
At a strictly positive discount the two gradients force a smoothness coefficient above the printed cap. This tests applicability of the premise in Corollary 10.5.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem paying_probe_separation (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P] :
    9/100 < |tableGradient (barrierObjective (logitReturn P (Measure.dirac ()) (1/1000) payingReward) (1/100)) 0 () true -
      tableGradient (barrierObjective (logitReturn P (Measure.dirac ()) (1/1000) payingReward) (1/100)) probeLogits () true| := by
  have hγ : (0:ℝ) ≤ 1/1000 := by norm_num
  have hlt : (1:ℝ)/1000 < 1 := by norm_num
  rw [paying_barrier_coordinate P _ hγ hlt, paying_barrier_coordinate P _ hγ hlt]
  simp only [paying_probe_probabilities.1,paying_probe_probabilities.2]
  norm_num

theorem paying_smooth_floor (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P] (β : ℝ)
    (hb : 0 < β) (hs : gradientSmooth (tableObjective (barrierObjective (logitReturn P (Measure.dirac ()) (1/1000) payingReward) (1/100))) β) :
    3/100 < β := by
  have h := (paying_probe_separation P).trans_le
    (smooth_table_coordinate _ β hs 0 probeLogits () true)
  linarith [h.trans_le (mul_le_mul_of_nonneg_left paying_probe_distance hb.le)]

theorem paying_cap_failure (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P] :
    let γ : ℝ := 1/1000
    let ε : ℝ := 20/999
    let μ := (Measure.dirac ())
    ∃ σ : Kernel Unit Bool, ∃ inst : IsMarkovKernel σ,
      letI := inst
      let M := stateMismatch (fun u => μ.real {u}) (visits (planMass P γ μ σ))
      let κ := barrierWeight γ ε M
      let J := barrierObjective (logitReturn P μ γ payingReward) κ
      stateValue P σ payingReward γ = topV P payingReward γ ∧
        M = 1 ∧ κ = 1/100 ∧
        ¬ ∃ β : ℝ, 0 < β ∧ gradientSmooth (tableObjective J) β ∧
          β ≤ 8 * γ / (1-γ)^3 + 2 * κ / (Fintype.card Unit : ℝ) := by
  intro γ ε μ
  have hγ : 0 ≤ γ := by norm_num [γ]
  have hlt : γ < 1 := by norm_num [γ]
  obtain ⟨f,hf,_⟩ := DiscountedRL.simultaneous P payingReward γ paying_range hγ hlt inferInstance
  let σ := Kernel.deterministic f (measurable_of_countable f)
  have hv : stateValue P σ payingReward γ = topV P payingReward γ :=
    funext fun s => (hf s).1.trans (hf s).2
  refine ⟨σ,inferInstance,?_⟩
  intro M κ J
  have hm : M = 1 := singleton_state_mismatch P σ γ hγ hlt
  have hk : κ = 1/100 := by norm_num [κ,hm,barrierWeight,γ,ε]
  refine ⟨hv,hm,hk,?_⟩
  rintro ⟨β,hb,hs,hcap⟩
  unfold J at hs
  rw [hk] at hs hcap
  have hn := paying_smooth_floor P β hb hs
  norm_num [γ] at hcap
  linarith

end BanditRLProof.PolicyGradient
