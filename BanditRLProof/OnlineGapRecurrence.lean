import Mathlib.Tactic
/-!
Orabona v10, Lemma 7.16, printed p. 114. We state the sign condition on the quadratic coefficient explicitly.
The negative-coefficient example tests only the convention that drops the second cap at zero.
-/

open Finset
noncomputable section
namespace BanditRL.OnlineAdaptiveEnergy

/-- The linear cap is unconditional. At zero the quadratic cap is inactive. -/
def stepCondition (a D : ℕ → ℝ) (b c : ℝ) (i : ℕ) : Prop :=
  D (i+1) ≤ D i + b * a i ∧
  (0 < D i → D (i+1) ≤ D i + c * (a i)^2 / (2 * D i))

theorem step_square {a D : ℕ → ℝ} {b c : ℝ} {i : ℕ}
    (hc : 0 ≤ c) (hd : 0 ≤ D i) (hm : D i ≤ D (i+1))
    (h : stepCondition a D b c i) :
    D (i+1)^2 - D i^2 ≤ (b^2+c) * (a i)^2 := by
  have h1 : (D (i+1) - D i)^2 ≤ (b * a i)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith [h.1]) 2
  have h2 : (D (i+1) - D i) * (2 * D i) ≤ c * (a i)^2 := by
    rcases hd.eq_or_lt with h0|hp
    · rw [← h0, mul_zero, mul_zero]
      exact mul_nonneg hc (sq_nonneg _)
    · exact (le_div_iff₀ (by positivity : 0 < 2 * D i)).mp (by linarith [h.2 hp])
  nlinarith only [h1,h2]

theorem prefix_square (a D : ℕ → ℝ) (b c : ℝ) (T : ℕ)
    (hc : 0 ≤ c) (hz : D 0 = 0)
    (hs : ∀ i < T, D i ≤ D (i+1) ∧ stepCondition a D b c i) :
    0 ≤ D T ∧ D T ^ 2 ≤ (b^2 + c) * ∑ i ∈ range T, (a i)^2 := by
  induction T with
  | zero => simp [hz]
  | succ n ih =>
    obtain ⟨hp,hb⟩ := ih (fun i hi => hs i (by omega))
    obtain ⟨hm,h⟩ := hs n (by omega)
    refine ⟨hp.trans hm, ?_⟩
    rw [sum_range_succ, mul_add]
    linarith only [hb, step_square hc hp hm h]

theorem recurrence_bound :
  ∀ (a D : ℕ → ℝ) (b c : ℝ), 0 ≤ c → (∀ i, 0 ≤ a i) →
    D 0 = 0 → Monotone D → (∀ i, stepCondition a D b c i) →
    ∀ T : ℕ, D T ≤ Real.sqrt ((b^2 + c) * ∑ i ∈ range T, (a i)^2) := by
  intro a D b c hc _ hz hm hs T
  exact Real.le_sqrt_of_sq_le
    (prefix_square a D b c T hc hz (fun i _ => ⟨hm (Nat.le_succ _), hs i⟩)).2

theorem negative_coefficient :
  ∃ (a D : ℕ → ℝ) (b c : ℝ), 0 < b ∧ c < 0 ∧ 0 < b^2 + c ∧
    (∀ i, 0 ≤ a i) ∧ D 0 = 0 ∧ Monotone D ∧ (∀ i, stepCondition a D b c i) ∧
    Real.sqrt ((b^2 + c) * ∑ i ∈ range 1, (a i)^2) < D 1 := by
  let a : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  let D : ℕ → ℝ := fun i => if i = 0 then 0 else 2
  refine ⟨a, D, 2, -1, by norm_num, by norm_num, by norm_num, ?_, by simp [D], ?_, ?_, ?_⟩
  · intro i
    simp only [a]
    split <;> norm_num
  · apply monotone_nat_of_le_succ
    intro i
    cases i <;> norm_num [D]
  · intro i
    cases i <;> norm_num [stepCondition, D, a]
  · norm_num [D,a]
    exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr (by norm_num)

theorem scaled_prefix (a L : ℕ → ℝ) (q : ℝ) (T : ℕ)
    (hq : 0 < q) (hz : L 0 = 0)
    (h : ∀ i < T, 0 ≤ a i ∧ L i ≤ L (i+1) ∧
      L (i+1) ≤ L i + 2 * a i / q ∧
      (0 < L i → L (i+1) ≤ L i + (a i)^2 / (2 * L i * q))) :
    q * L T ≤ Real.sqrt ((4 + q) * ∑ i ∈ range T, (a i)^2) := by
  let D := fun i => q * L i
  have hs : ∀ i < T, D i ≤ D (i+1) ∧ stepCondition a D 2 q i := by
    intro i hi
    obtain ⟨_,hm,h1,h2⟩ := h i hi
    refine ⟨mul_le_mul_of_nonneg_left hm hq.le, ?_, ?_⟩
    · calc
        D (i+1) ≤ q * (L i + 2 * a i / q) := mul_le_mul_of_nonneg_left h1 hq.le
        _ = D i + 2 * a i := by dsimp [D]; field_simp
    · intro hd
      have hp : 0 < L i := pos_of_mul_pos_right hd hq.le
      calc
        D (i+1) ≤ q * (L i + (a i)^2 / (2 * L i * q)) :=
          mul_le_mul_of_nonneg_left (h2 hp) hq.le
        _ = D i + q * (a i)^2 / (2 * D i) := by dsimp [D]; field_simp
  have he := (prefix_square a D 2 q T hq.le (by simp [D,hz]) hs).2
  norm_num only [show (2:ℝ)^2 = 4 by norm_num] at he
  exact Real.le_sqrt_of_sq_le he

theorem parameter_bound :
  ∀ (a L : ℕ → ℝ) (α : ℝ) (T : ℕ), 0 < α → L 0 = 0 →
    (∀ i < T, 0 ≤ a i ∧ L i ≤ L (i+1) ∧
      L (i+1) ≤ L i + 2 * a i / α^2 ∧
      (0 < L i → L (i+1) ≤ L i + (a i)^2 / (2 * L i * α^2))) →
    α^2 * L T ≤ Real.sqrt ((4 + α^2) * ∑ i ∈ range T, (a i)^2) := by
  intro a L α T hα hz h
  exact scaled_prefix a L (α^2) T (by positivity) hz h

theorem conditional_regret :
  ∀ (a L : ℕ → ℝ) (d T : ℕ) (R : ℝ), 1 < d → L 0 = 0 →
    (∀ i < T, 0 ≤ a i ∧ L i ≤ L (i+1) ∧
      L (i+1) ≤ L i + 2 * a i / Real.log d ∧
      (0 < L i → L (i+1) ≤ L i + (a i)^2 / (2 * L i * Real.log d))) →
    R ≤ (Real.log d + Real.log d) * L T →
    R ≤ 2 * Real.sqrt ((4 + Real.log d) * ∑ i ∈ range T, (a i)^2) := by
  intro a L d T R hd hz h hr
  have hp : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
  have he := scaled_prefix a L (Real.log d) T hp hz h
  linarith only [he, hr]

end BanditRL.OnlineAdaptiveEnergy
