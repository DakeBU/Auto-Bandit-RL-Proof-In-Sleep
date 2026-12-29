import BanditRLProof.OnlineVariableLeader
import Tests.OnlineStrongAttainment

open Set Finset BanditRL.OnlineLearning BanditRL.OnlineLearning.Leader
noncomputable section
namespace Tests.RatesCanary

def η (i : ℕ) : ℝ := if i = 0 then 1 else 2
def h (i : ℕ) : ℝ := if i = 0 then 2 else 0
def x (i : ℕ) : ℝ := if i = 0 then 0 else -2
def ψ (z : ℝ) : ℝ := z^2
def ℓ (i : ℕ) (z : ℝ) : EReal := ((h i * z : ℝ) : EReal)
def g (i : ℕ) := h i • ContinuousLinearMap.id ℝ ℝ

theorem laws : penaltyLaw univ ψ 2 ∧ supportedLosses univ ℓ 2 ∧
    IsMinOn ψ univ 0 ∧ (∀ i < 2, 0 < η i) ∧
    ∀ i < 2, ∀ z ∈ (univ : Set ℝ), (ℓ i (x i)).toReal + g i (z-x i) ≤ (ℓ i z).toReal := by
  have hs (i : ℕ) (z y : ℝ) : (ℓ i z).toReal + g i (y-z) ≤ (ℓ i y).toReal := by
    simp only [ℓ,g,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
      EReal.toReal_coe]
    exact le_of_eq (by ring)
  refine ⟨⟨univ_nonempty,isClosed_univ,by norm_num,Tests.AttainCanary.square_strong convex_univ,?_⟩,
    ?_,?_,?_,fun i _ z _ => hs i _ z⟩
  · intro r
    exact isClosed_univ.inter (isClosed_le (continuous_id.pow 2) continuous_const)
  · intro i _ z _
    exact ⟨by simp only [ℓ,EReal.toReal_coe],g i,fun y _ => hs i z y⟩
  · intro z _
    simpa [ψ] using sq_nonneg z
  · intro i _
    unfold η
    split <;> norm_num

theorem two_decisions : play univ (scaledPenalty ψ (ψ 0) η 2) ℓ x 2 := by
  intro i hi
  apply (choices_iff_min _ laws.2.1 hi.le).mpr
  refine ⟨mem_univ _,?_⟩
  intro z _
  interval_cases i
  · simpa [scaledPenalty,ψ,x,η] using sq_nonneg z
  · simp only [scaledPenalty,ψ,x,η,ℓ,h,EReal.toReal_coe,sum_range_one]
    norm_num
    nlinarith [sq_nonneg (z+2)]

theorem correction_needed :
    let A := (ψ (-2) - ψ 0) / η 1 + ∑ i ∈ range 2, η i / (2*2) * ‖g i‖^2
    let D := ∑ i ∈ range (2-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ 0)
    let R := comparatorRegret (fun i z => (ℓ i z).toReal) x (-2) 2
    R = 4 ∧ A = 3 ∧ D = 2 ∧ A < R ∧ R ≤ A + D := by
  intro A D R
  have hb : R ≤ A+D := variable_regret univ ψ 2 ℓ 2 η 0 x (-2) g laws.1 laws.2.1
    (by norm_num) laws.2.2.2.1 (mem_univ _) laws.2.2.1 two_decisions (mem_univ _) laws.2.2.2.2
  refine ⟨?_,?_,?_,?_,hb⟩ <;>
    norm_num [R,A,D,comparatorRegret,Finset.sum_range_succ,ℓ,ψ,η,x,h,g,norm_smul,
      ContinuousLinearMap.norm_id,Real.norm_eq_abs]

/-- Relative supports need not be bounded by the Lipschitz constant on the carrier. -/
theorem boundary_support :
    let G := (-2:ℝ) • ContinuousLinearMap.id ℝ ℝ
    (∀ y ∈ Ici (0:ℝ), ∀ z ∈ Ici (0:ℝ), |(0:ℝ)-0| ≤ 1*‖y-z‖) ∧
    (∀ z ∈ Ici (0:ℝ), 0 + G (z-0) ≤ 0) ∧ 1 < ‖G‖ := by
  intro G
  refine ⟨fun y _ z _ => by simp,?_,?_⟩
  · intro z hz
    have : 0 ≤ z := hz
    simp only [G,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    linarith
  · norm_num [G,norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs]

end Tests.RatesCanary
