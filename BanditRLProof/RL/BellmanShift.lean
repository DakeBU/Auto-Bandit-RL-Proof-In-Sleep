import BanditRLProof.RL.HistoryPolicy

/-!
A counterexample to the unrestricted countable-state converse of Theorem 1.8.
Every transition is a point mass at the next integer. The continuation doubles
at each step, exactly cancelling the discount, while rewards vanish.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.DiscountedRL.ShiftExample

def step : Kernel (ℕ × Unit) ℕ :=
  Kernel.deterministic (fun x => x.1 + 1) (measurable_of_countable _)

instance : IsMarkovKernel step := by unfold step; infer_instance

def g (x : ℕ × Unit) : ℝ := 2 ^ x.1

def peak (s : ℕ) : ℝ := ⨆ a : Unit, g (s,a)

/-- Each row integrates the proposed continuation. No policy earns a positive reward. -/
theorem witness :
  (∀ x, Integrable peak (step x) ∧
    g x = (0 : ℝ) + (1/2 : ℝ) * ∫ s, peak s ∂step x) ∧
  (∀ π : Policy ℕ Unit, ∀ x, historyQ step π (fun _ => 0) (1/2) x = 0) ∧
  (∀ x, g x ≠ ⨆ π : Policy ℕ Unit, historyQ step π (fun _ => 0) (1/2) x) ∧
  ¬ BddAbove (Set.range g) := by
  have hπ (π : Policy ℕ Unit) (x : ℕ × Unit) :
      historyQ step π (fun _ => 0) (1/2) x = 0 := by
    unfold historyQ expected pathReturn
    simp
  refine ⟨?_,hπ,?_,?_⟩
  · intro x
    rw [step, Kernel.deterministic_apply, integral_dirac]
    refine ⟨integrable_dirac (by simp),?_⟩
    simp only [peak, g, ciSup_const, pow_succ]
    ring
  · intro x
    letI : Nonempty (Policy ℕ Unit) := ⟨fixedRule (fun _ => ())⟩
    simp only [hπ, ciSup_const, g]
    positivity
  · rintro ⟨C,hC⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
    exact hn.not_ge (hC (Set.mem_range_self (n,())))

end BanditRLProof.DiscountedRL.ShiftExample
