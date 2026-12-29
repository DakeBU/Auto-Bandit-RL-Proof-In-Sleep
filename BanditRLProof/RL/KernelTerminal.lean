import BanditRLProof.RL.BranchDistribution

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Track the payoff at the terminal history.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def terminalValue {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (n : ℕ) (s : ℕ → ↥D) : ℝ :=
  (n:ℝ)*(sSup ((fun x => w ⬝ᵥ x) '' D)) - ∑ i ∈ range n, w ⬝ᵥ (s i).val

theorem terminal_measurable {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (n : ℕ) :
    Measurable (terminalValue (D := D) w n) := by
  unfold terminalValue
  refine measurable_const.sub (Finset.measurable_sum _ fun i _ => ?_)
  unfold dotProduct
  exact Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)).eval

theorem terminal_bound {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (n : ℕ) (s : ℕ → ↥D) :
    |terminalValue w n s| ≤ n := by
  have hs : |∑ i ∈ range n, w ⬝ᵥ (s i).val| ≤ (n:ℝ)*(1/2) := calc
    _ ≤ ∑ i ∈ range n, |w ⬝ᵥ (s i).val| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, (1/2:ℝ) := sum_le_sum fun i _ => hu _ (s i).property
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [terminalValue,ht]
  have hp : 0 ≤ (n:ℝ)*(1/2) := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp]
  linarith

theorem past_pay {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool) :
    (∑ i ∈ range h.length, w ⬝ᵥ (pastActions x₀ f ω h i).val) =
      vectorPay d (fun k => (tapedAction x₀ f ω k).val) w h := by
  induction h with
  | nil => simp [vectorPay]
  | cons b h ih =>
    rw [List.length_cons, sum_range_succ', past_step, vectorPay]
    simp only [actionCons]
    exact congrArg (fun r => r + w ⬝ᵥ (tapedAction x₀ f ω h).val) ih

theorem terminal_pay {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (h : List.Vector Bool n) :
    terminalValue w n (pastActions x₀ f ω h.toList) =
      (n:ℝ)*(sSup ((fun x => w ⬝ᵥ x) '' D)) - vectorPay d (fun k => (tapedAction x₀ f ω k).val) w h.toList := by
  have hp := past_pay x₀ f w ω h.toList
  rw [h.toList_length] at hp
  rw [terminalValue, hp]

end BanditRLProof.RL.AngularLower
