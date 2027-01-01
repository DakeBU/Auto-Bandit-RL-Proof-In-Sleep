import BanditRLProof.RL.PlanningImprovement

/-!
Agarwal et al., June 27, 2026, pp. 8 and 15. Exact policy iteration.
A repeated policy already attains both optima. A fixed tie selector additionally
forces stabilization. Checking the unchanged update costs at most one more step.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)

def optimalRule (f : S → A) : Prop :=
  let π := Kernel.deterministic f (measurable_of_countable f)
  (∀ s, stateValue P π r γ s = topV P r γ s) ∧
  (∀ x, evalQ P r γ f x = topQ P r γ x)

end

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

/-- Even with varying tie choices, revisiting a rule implies optimality from its first visit. -/
theorem recurrence_optimal (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (p : ℕ → S → A) (hp : improves P r γ p) (i j : ℕ) (hij : i < j) (he : p i = p j) :
    ∀ n ≥ i, optimalRule P r γ (p n) := by
  let e (n : ℕ) := ‖topQ P r γ - evalQ P r γ (p n)‖
  have pos (n) : 0 ≤ e n := norm_nonneg _
  have step (k) : e (k+1) ≤ γ * e k := improvement_contraction P hr hγ hlt _ _ (hp k)
  have anti : Antitone e := antitone_nat_of_succ_le fun n =>
    (step n).trans (mul_le_of_le_one_left (pos n) hlt.le)
  have exactQ (k : ℕ) (hk : i ≤ k) : evalQ P r γ (p k) = topQ P r γ := by
    have eq : e i = e j := by unfold e; rw [he]
    have hi : e i ≤ γ * e i := eq.trans_le ((anti (show i+1 ≤ j from hij)).trans (step i))
    have ez : e i ≤ 0 := by
      by_contra! h
      exact (mul_lt_of_lt_one_left h hlt).not_ge hi
    have hzero : e k = 0 := le_antisymm ((anti hk).trans ez) (pos k)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  have next (k : ℕ) (hk : i ≤ k) : optimalRule P r γ (p (k+1)) := by
    have h := hp k
    rw [exactQ k hk] at h
    exact (bounded_criterion P r γ hr hγ hlt inferInstance).2.2 _ h
  intro n hn
  rcases hn.eq_or_lt with h|h
  · rw [← h,he,show j = (j-1)+1 by omega]
    exact next _ (by omega)
  · rw [show n = (n-1)+1 by omega]
    exact next _ (by omega)

/-- With a fixed selector, the distinct prefix ends in a constant optimal tail. -/
theorem fixed_selector_stop (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (G : (S × A → ℝ) → S → A) (hg : ∀ q, greedyFor q (G q))
    (p : ℕ → S → A) (hp : ∀ k, p (k+1) = G (evalQ P r γ (p k))) :
    ∃ k < Fintype.card A ^ Fintype.card S,
      optimalRule P r γ (p k) ∧ (∀ n ≥ k, p n = p k) ∧
      (∀ i j, i < j → j ≤ k → p i ≠ p j) := by
  classical
  let N := Fintype.card A ^ Fintype.card S
  have hi : improves P r γ p := fun k => by rw [hp]; exact hg _
  have rep : ∃ i : ℕ, i < N ∧ ∃ j, i < j ∧ p i = p j := by
    obtain ⟨i,j,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N+1) => p k.val)
      (by rw [Fintype.card_fin,Fintype.card_fun]; exact Nat.lt_succ_self N)
    rcases (Fin.val_ne_of_ne hne).lt_or_gt with hlt'|hlt'
    · exact ⟨i.val,by omega,j.val,hlt',h⟩
    · exact ⟨j.val,by omega,i.val,hlt',h.symm⟩
  let i := Nat.find rep
  obtain ⟨hN,j,hij,h⟩ := Nat.find_spec rep
  have opt := recurrence_optimal P hr hγ hlt p hi i j hij h
  have after (n : ℕ) (hn : i < n) : p n = G (topQ P r γ) := by
    have he := funext (opt (n-1) (by omega)).2
    exact (show p n = p ((n-1)+1) by congr 1; omega).trans
      ((hp _).trans (congrArg G he))
  refine ⟨i,hN,opt _ le_rfl,?_,?_⟩
  · intro n hn
    rcases hn.eq_or_lt with h'|h'
    · exact congrArg p h'.symm
    · exact (after n h').trans (h.trans (after j hij)).symm
  · intro a b hab hbi hab'
    exact Nat.find_min rep (lt_of_lt_of_le hab hbi)
      ⟨lt_trans (lt_of_lt_of_le hab hbi) hN,b,hab,hab'⟩

end BanditRLProof.DiscountedRL
