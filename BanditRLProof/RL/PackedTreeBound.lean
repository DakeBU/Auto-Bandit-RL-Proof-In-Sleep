import BanditRLProof.RL.TreePolicyBudget
import BanditRLProof.RL.SignPacking
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 201–206. Exponential query lower bound for the adjusted layered model.
The statement concerns signed means, Gaussian replies and fixed budgets on listed layers.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds BanditRLProof.FiniteHorizonRL
noncomputable section
namespace BanditRLProof.LinearTree

/-- Action count rounded down after evaluating the real exponential. -/
def packedCount (d : ℕ) : ℕ := ⌊Real.exp ((d:ℝ) / 144)⌋₊

theorem packed_count :
  ∀ (d : ℕ), 720 ≤ d →
    20 ≤ packedCount d ∧ 2^(d/144) ≤ packedCount d ∧
    2 * (packedCount d:ℝ) ≤ Real.exp (d * (1/6:ℝ)^2/2) := by
  intro d hd
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hp : 2^(d/144) ≤ packedCount d := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ Real.exp 1 ^ (d/144) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp ((d/144:ℕ):ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 144)]
        exact_mod_cast Nat.div_mul_le_self d 144
  refine ⟨le_trans (by decide : 20 ≤ 2^5)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ d/144 by omega)).trans hp),hp,?_⟩
  calc
    _ ≤ Real.exp 1 * Real.exp ((d:ℝ)/144) :=
      mul_le_mul he (Nat.floor_le (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [show (720:ℝ) ≤ d by exact_mod_cast hd]

theorem absorb_factor (k : ℕ) (hk : 12 ≤ k) : 40*(2*k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem budget_scale :
  ∀ (d H n : ℕ), 3456 ≤ d → 24 ≤ H →
    let m := min H (d/144)
    2^m ≤ 40*n*m → 2^(m/2) ≤ n ∧ 2^(min d H / 288) ≤ n := by
  intro d H n hd hH m hb
  have hm : 24 ≤ m := by unfold m; omega
  have hi := absorb_factor (m/2) (by omega)
  have hl : 40*m ≤ 2^(m/2) := le_trans (by omega) hi
  have hc : 2^(m/2) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 40*m by omega)
    calc
      _ ≤ 2^(m/2) * 2^(m/2) := Nat.mul_le_mul_left _ hl
      _ ≤ 2^m := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 40*n*m := hb
      _ = _ := by ring
  exact ⟨hc,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show min d H / 288 ≤ m / 2 by unfold m; omega)) hc⟩

theorem packed_lower :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)] [Nonempty A]
    (d H : ℕ) [MeasurableSpace (LayerQuery A H)] [MeasurableSingletonClass (LayerQuery A H)],
    3456 ≤ d → 24 ≤ H → Fintype.card A = packedCount d →
    ∃ v : A → Fin d → ℝ, separated (1/6) v ∧
      (∀ (k : A) (h : ℕ) (hh : h < H) (s : PathState A), listed h (view s) →
        let M := adjustedMDP (1/6) v k H
        ∀ a, M.bellmanQ (M.optimalValueAt (h+1) hh) s a =
          treeScore (1/6) v k (view s,a)) ∧
      ∀ {X : Type*} [MeasurableSpace X]
        (D : SearchRule A (LayerQuery A H) (PathState A) X)
        (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
        (hh : 0 < H) (π : ∀ k, X → MarkovPolicy (adjustedMDP (1/6) v k H))
        (p : X → A → ℝ) (w : A → X → Bool) (hw : ∀ k, Measurable (w k)),
        let s : PathState A := some ⟨[],List.nodup_nil⟩
        (∀ a, Measurable (fun x => p x a)) →
        (∀ k x a, p x a = ((π k x).actionKernel ⟨0,hh⟩ s).real {a}) →
        (∀ k x, w k x = true → (π k x).valueAt 0 hh.le s ≥
          (adjustedMDP (1/6) v k H).optimalValueAt 0 hh.le s - 1/20) →
        (∀ k, (1:ℝ)/10 ≤ ∫ x, acceptance D nextReply (meanReply (1/6) v) k (w k) (hw k) n x ∂ν) →
        2^(min H (d/144) / 2) ≤ n ∧ 2^(min d H / 288) ≤ n := by
  intro A _ _ _ _ _ _ _ d H _ _ hd hH hcard
  obtain ⟨hN,hpow,hsize⟩ := packed_count d (by omega)
  rw [← hcard] at hN hpow hsize
  obtain ⟨U,hr,hu,hunit,hpair⟩ := separated_words d (Fintype.card A) (1/6)
    (by omega) (by norm_num) le_rfl hsize
  let e := Fintype.equivFin A
  let v := fun a => direction (U (e a))
  have hv : separated (1/6) v :=
    ⟨hr,hu,fun a => hunit (e a),fun a b h => hpair _ _ (e.injective.ne h)⟩
  refine ⟨v,hv,?_,?_⟩
  · intro k h hh s hs
    exact (optimal_scores (1/6) v hv k H h hh s hs).2
  intro X _ D ν _ n hh π p w hw s hp hc hwπ ha
  let m := min H (d/144)
  have hm : 0 < m := by unfold m; omega
  have hmN : 2^m ≤ Fintype.card A :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)) hpow
  exact budget_scale d H n hd hH (policy_budget (1/6) v hv D ν n m hm
    (min_le_left _ _) hN hmN hh π p w hw hp hc hwπ ha)

end BanditRLProof.LinearTree
