import BanditRLProof.RL.PlanningStop
import Tests.PlanningImprovement
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SweepCanary
noncomputable section
namespace Tests.StopCanary

theorem changing_optima :
    (∀ k, optimalRule loop 0 (1/2) (flipRule k)) ∧
    ¬ ∃ n, ∀ k ≥ n, flipRule k = flipRule n := by
  constructor
  · have h := recurrence_optimal loop (r := 0) (γ := 1/2) (by simp) (by norm_num) (by norm_num)
      flipRule ties.1 0 2 (by decide) (ties.2 0).2.1.symm
    exact fun k => h k (Nat.zero_le _)
  · rintro ⟨n,hn⟩
    exact (ties.2 n).1 (hn (n+1) (by omega))

def pick (q : Unit × Bool → ℝ) : Unit → Bool :=
  fun s => decide (q (s,false) ≤ q (s,true))

theorem last_possible :
    let p : ℕ → Unit → Bool := fun n _ => decide (0 < n)
    (∀ q, greedyFor q (pick q)) ∧
    (∀ k, p (k+1) = pick (evalQ loop r 0 (p k))) ∧
    p 0 ≠ p 1 ∧ (∀ k ≥ 1, p k = p 1) ∧ optimalRule loop r 0 (p 1) ∧
    evalQ loop r 0 (p 0) = topQ loop r 0 ∧ ¬optimalRule loop r 0 (p 0) := by
  intro p
  have hr (x) : r x ∈ Set.Icc 0 1 := by unfold r; split <;> simp
  have ev (f) : evalQ loop r 0 f = r := by
    funext x
    rw [fixed_policy_step loop hr le_rfl zero_lt_one f x,zero_mul,add_zero]
  have hg (q) : greedyFor q (pick q) := by
    intro s a
    unfold pick
    by_cases h : q (s,false) ≤ q (s,true)
    · cases a <;> simp [h]
    · cases a <;> simp [h,le_of_not_ge h]
  have seq (k) : p (k+1) = pick (evalQ loop r 0 (p k)) := by
    rw [ev]
    funext s
    simp [pick,p,r]
  have different : p 0 ≠ p 1 := by
    intro h
    have := congrFun h ()
    simp [p] at this
  obtain ⟨k,hk,hopt,hst,_⟩ := fixed_selector_stop loop hr le_rfl zero_lt_one pick hg p seq
  norm_num at hk
  have ek : k = 1 := by
    have h0 : k ≠ 0 := by
      rintro rfl
      exact different (hst 1 (by decide)).symm
    omega
  subst k
  refine ⟨hg,seq,different,hst,hopt,(ev (p 0)).trans ((ev (p 1)).symm.trans (funext hopt.2)),?_⟩
  intro hbad
  have eq (f) (h : optimalRule loop r 0 f) : r ((), f ()) = topV loop r 0 () := by
    have hs := deterministic_consistency loop f hr le_rfl zero_lt_one ()
    change _ = evalQ loop r 0 f ((),f ()) at hs
    rw [ev] at hs
    exact hs.symm.trans (h.1 ())
  have neq := (eq _ hbad).trans (eq _ hopt).symm
  norm_num [p,r] at neq

#print axioms changing_optima
#print axioms last_possible
end Tests.StopCanary
