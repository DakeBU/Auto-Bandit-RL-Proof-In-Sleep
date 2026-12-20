import BanditRLProof.OnlineKTWitnessCertificate
import BanditRLProof.OnlineUnboundedOSD
import BanditRLProof.OnlineKTOCO

/-!
Orabona, arXiv:1912.13213v10, printed p. 216, equation (13.2).
Use Algorithms 2.2, 12.3 and 13.2 with L = ε = 1. The actual scalar regret
against 100 exceeds the printed bound. This concerns the specified OSD schedule.
-/

namespace BanditRL.OnlineKT.ScalarWitness

noncomputable section
open BanditRL.OnlineGradientDescent BanditRL.OnlineLearning BanditRL.OnlineKT Finset

def unitBall : Domain ℝ where
  carrier := Set.Icc (-1) 1
  nonempty := ⟨0, by norm_num⟩
  closed := isClosed_Icc
  convex := convex_Icc _ _

def schedule (n : ℕ) : ℝ := Real.sqrt 2 / (2 * Real.sqrt (↑(n+1 : ℕ) : ℝ))
def losses (n : ℕ) (x : ℝ) : ℝ := g (n+1) * x
def vPlay : ℕ → ℝ := BanditRL.OnlineSubgradientDescent.iterate unitBall schedule
  (fun n x => (losses n x : EReal)) 0
def slopes (n : ℕ) : ℝ := g (n+1) * vPlay n
def xPlay (n : ℕ) : ℝ := ktPredict 1 1 slopes n * vPlay n

theorem project_clip (z : ℝ) :
    project unitBall z = max (-1) (min 1 z) := by
  rcases le_total 1 z with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    apply project_eq_of_variational unitBall z 1 (by norm_num [unitBall])
    intro w hw
    change (w-1)*(z-1) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2) (sub_nonneg.mpr h)
  rw [min_eq_right h]
  rcases le_total (-1) z with a | a
  · rw [max_eq_right a]
    apply project_eq_of_variational unitBall z z ⟨a,h⟩
    intro w _
    simp
  rw [max_eq_left a]
  apply project_eq_of_variational unitBall z (-1) (by norm_num [unitBall])
  intro w hw
  change (w-(-1))*(z-(-1)) ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.1) (sub_nonpos.mpr a)

theorem next_direction (n : ℕ) :
    vPlay (n+1) = max (-1) (min 1 (vPlay n - schedule n * g (n+1))) := by
  have sel (x : ℝ) : BanditRL.OnlineSubgradientDescent.currentSubgradient
      (fun y => (losses n y : EReal)) x = g (n+1) := by
    have a := BanditRL.OnlineUnboundedOSD.currentSubgradient_affine (g (n+1)) x 0
    change BanditRL.OnlineSubgradientDescent.currentSubgradient
        (fun y => ((y * g (n+1) + 0 : ℝ) : EReal)) x = g (n+1) at a
    simpa only [add_zero,losses,mul_comm] using a
  unfold vPlay
  rw [BanditRL.OnlineSubgradientDescent.iterate, BanditRL.OnlineSubgradientDescent.step,
    sel,smul_eq_mul,project_clip]

theorem track (n : ℕ) :
    (run n).v = vPlay n ∧
    (run n).a = ∑ i ∈ range n, slopes i ∧
    (run n).b = ∑ i ∈ range n, slopes i * ktPredict 1 1 slopes i ∧
    (run n).r = comparatorRegret losses xPlay 100 n := by
  induction n with
  | zero =>
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [run,comparatorRegret]
  | succ n ih =>
    obtain ⟨hv,ha,hb,hr⟩ := ih
    have z : -((run n).a / (↑(n+1 : ℕ) : ℝ)) * (1 - (run n).b) = ktPredict 1 1 slopes n := by
      rw [ktPredict_update,ha,hb]
      simp only [Nat.cast_add,Nat.cast_one,div_one,mul_one,neg_div]
    rw [run]
    refine ⟨?_,?_,?_,?_⟩
    · rw [next_direction,← hv]
      rfl
    · simp only [step,hv,ha,sum_range_succ]
      rfl
    · simp only [step,z,hv,sum_range_succ]
      rw [hb]
      rfl
    · rw [comparatorRegret_eq_sum] at hr ⊢
      rw [sum_range_succ]
      simp only [step,z,hv,hr]
      rfl

theorem algorithm_violation :
  (∀ n : ℕ, ∀ x y : ℝ, |losses n x - losses n y| ≤ |x - y|) ∧
  (∀ n : ℕ, ∀ x y : ℝ, losses n x + g (n+1) * (y - x) = losses n y) ∧
  (∀ n : ℕ, |vPlay n| ≤ 1 ∧ |slopes n| ≤ 1) ∧
  100 * (Real.sqrt (Real.log (Real.exp 1 * 100 * 512 + 1)) + 1) * Real.sqrt (2 * 512) + 1 <
    comparatorRegret losses xPlay 100 512 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n x y
    rw [losses,losses,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (gradients _)
  · intro n x y
    unfold losses
    ring
  · intro n
    have h : |vPlay n| ≤ 1 := abs_le.mpr
      (BanditRL.OnlineSubgradientDescent.iterate_mem unitBall schedule
        (fun t x => (losses t x : EReal)) 0 (by norm_num [unitBall]) n)
    refine ⟨h,?_⟩
    rw [slopes,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gradients _)).trans h
  · exact lt_of_lt_of_eq violation.2 (track 512).2.2.2

end
end BanditRL.OnlineKT.ScalarWitness
