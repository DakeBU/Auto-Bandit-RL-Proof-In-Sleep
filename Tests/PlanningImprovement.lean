import BanditRLProof.RL.PlanningImprovement
import Tests.PlanningValue

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.SweepCanary

def flipRule : ℕ → Unit → Bool
  | 0, _ => false
  | k+1, s => !(flipRule k s)

theorem ties :
    improves loop 0 (1/2) flipRule ∧
    ∀ k, flipRule (k+1) ≠ flipRule k ∧ flipRule (k+2) = flipRule k ∧
      evalQ loop 0 (1/2) (flipRule k) = 0 := by
  have hr (x : Unit × Bool) : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have he (k) : evalQ loop 0 (1/2) (flipRule k) = 0 := by
    funext x
    refine point_eq_potential (transition loop
      (Kernel.deterministic (flipRule k) (measurable_of_countable _))) (r := 0)
      hr (by norm_num) (by norm_num) (q := 0) (B := 0) (by simp) (by simp) x
  constructor
  · intro k
    rw [he]
    exact fun _ _ => le_rfl
  intro k
  refine ⟨?_,by funext s; simp [flipRule],he k⟩
  intro h
  have ht := congrFun h ()
  rw [flipRule] at ht
  cases h' : flipRule k () <;> simp [h'] at ht

theorem upgrade :
    greedyFor (evalQ loop r (1/2) bad) (fun _ => true) ∧
    evalQ loop r (1/2) bad ((),false) = 0 ∧
    backup loop r (1/2) (evalQ loop r (1/2) bad) ((),false) = 1/2 ∧
    evalQ loop r (1/2) (fun _ => true) ((),false) = 1 := by
  have hr (x) : r x ∈ Set.Icc 0 1 := by unfold r; split <;> simp
  have he (f : Unit → Bool) (x) :
      evalQ loop r (1/2) f x = r x + 1/2 * evalQ loop r (1/2) f ((),f ()) := by
    rw [fixed_policy_step loop hr (by norm_num) (by norm_num) f x]
    simp only [loop,Kernel.deterministic_apply,integral_dirac]
  have z : evalQ loop r (1/2) bad ((),false) = 0 := by
    have h := he bad ((),false)
    norm_num [r,bad] at h ⊢
    linarith
  have e : evalQ loop r (1/2) bad = r := by
    funext x
    rw [he bad x,show bad () = false by rfl,z]
    ring
  have hg : greedyFor r (fun _ => true) := by
    intro s a
    cases a <;> simp [r]
  have hm (s) : maxValue r s = 1 := by
    exact le_antisymm (ciSup_le (hg s))
      (le_ciSup (Set.finite_range (fun a => r (s,a))).bddAbove true)
  refine ⟨by rw [e]; exact hg,z,?_,?_⟩
  · rw [e,backup,show maxValue r = fun _ => 1 from funext hm]
    norm_num [r]
  · have h := he (fun _ => true) ((),true)
    rw [he _ ((),false)]
    norm_num [r] at h ⊢
    linarith

#print axioms ties
#print axioms upgrade
end Tests.SweepCanary
