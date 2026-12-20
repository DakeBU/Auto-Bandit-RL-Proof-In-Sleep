import BanditRLProof.RL.StageSelection
import BanditRLProof.RL.TwoRoundNonattainment

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open BanditRLProof.FiniteHorizonRL.TwoRounds
noncomputable section
namespace Tests.StageCanary

def two : Model Unit ℕ where
  P _ := Kernel.deterministic (fun _ => ()) measurable_const
  prob _ := by infer_instance
  r n x := if n = 0 then payoff x.2 else 0
  meas _ := measurable_of_countable _
  bounds n x := by
    split
    · exact nonattainment.1 _
    · simp

def readRule (π : Rule Unit ℕ) (h : Past Unit ℕ) : BanditRLProof.DiscountedRL.Policy Unit ℕ
  | [], _ => ⟨π.law 1 (h,()),inferInstance⟩
  | (_,a) :: _, _ => ⟨π.law 0 (push h ((),a),()),inferInstance⟩

theorem same_return (π : Rule Unit ℕ) (h : Past Unit ℕ) :
    runV two π 2 h () = total (readRule π h) := by
  have he (a : ℕ) : runQ two π 2 h ((),a) = afterFirst (readRule π h) a := by
    rw [show 2 = 1 + 1 by rfl,runQ_step]
    simp only [two,Kernel.deterministic_apply,integral_dirac,runV,runQ,Nat.one_ne_zero,
      if_false,if_true,integral_zero,add_zero,zero_add]
    rfl
  unfold runV
  simp only [he]
  rfl

theorem boundary (h : Past Unit ℕ) :
    (⨆ π, runV two π 2 h ()) = 1 ∧ (∀ π, runV two π 2 h () < 1) ∧
    (∀ a, (⨆ π, runQ two π 2 h ((),a)) = 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ π, 1 ≤ runV two π 2 h () + ε) := by
  have h1 (a : ℕ) : bell two 1 ((),a) = payoff a := by simp [bell,two,envelope]
  have hu : envelope (bell two 1) () = 1 := by
    simp only [envelope,h1]
    exact nonattainment.2.2.1
  have h2 (a : ℕ) : bell two 2 ((),a) = 1 := by
    rw [show 2 = 1 + 1 by rfl,bell]
    simpa only [two,Kernel.deterministic_apply,integral_dirac, Nat.one_ne_zero,
      if_false,zero_add] using hu
  have hv : envelope (bell two 2) () = 1 := by simp [envelope,h2]
  have hr := countable_actions two 2
  obtain ⟨hq,hs,_⟩ := finite_optimum two 2 inferInstance (by decide) hr
  refine ⟨(hs 2 le_rfl h ()).trans hv,?_,fun a => (hq 2 le_rfl h ((),a)).trans (h2 a),?_⟩
  · intro π
    rw [same_return]
    exact nonattainment.2.2.2.2.2.1 _
  · intro ε he
    obtain ⟨f,hf,hg⟩ := simultaneous_approx two hr ε he
    exact ⟨byState f hf,hv.symm.trans_le ((hg 2 le_rfl h).2 ())⟩

example {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] [Finite A]
    (M : Model S A) (H : ℕ) (hH : 0 < H) :
    ∃ π, ∀ h s, runV M π H h s = ⨆ ρ, runV M ρ H h s := by
  obtain ⟨f,hf,hg⟩ := finite_selector M
  obtain ⟨_,hv,_,_,h⟩ := finite_optimum M H inferInstance hH (countable_actions M H)
  exact ⟨byState f hf,fun a s =>
    ((h f hf (fun n _ => hg n) H le_rfl a).1 s).trans (hv H le_rfl a s).symm⟩

#print axioms same_return
#print axioms boundary
end Tests.StageCanary
