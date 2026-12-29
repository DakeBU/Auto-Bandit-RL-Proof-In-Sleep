import BanditRLProof.RL.LinearTree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-!
Agarwal et al., June 27, 2026, Appendix B, p. 201. A finite proof of the required packing at an explicit size.
The exponential moment sums over all Boolean words without normalization.
-/

open Matrix Finset
noncomputable section
namespace BanditRLProof.LinearTree

/-- Represent a bit by a sign. -/
def signBit (b : Bool) : ℝ := if b then 1 else -1

/-- Unnormalized inner product of the sign words. -/
def overlap {d : ℕ} (u v : Fin d → Bool) :=
  ∑ i, signBit (u i) * signBit (v i)

/-- Normalize each sign by the square root of the dimension. -/
def direction {d : ℕ} (u : Fin d → Bool) (i : Fin d) :=
  signBit (u i) / Real.sqrt d

theorem overlap_moment :
  ∀ (d : ℕ) (u : Fin d → Bool) (t : ℝ),
    (∑ v : Fin d → Bool, Real.exp (t * overlap u v)) ≤
      2^d * Real.exp (d * t^2 / 2) := by
  intro d u t
  let f := fun i : Fin d => fun b : Bool => Real.exp (t * (signBit (u i) * signBit b))
  have hb (i : Fin d) : (∑ b, f i b) ≤ 2 * Real.exp (t^2/2) := by
    calc
      _ = 2 * Real.cosh t := by
        cases hi : u i <;> simp [f, signBit, hi, Real.cosh_eq] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (by norm_num)
  calc
    _ = ∑ v : Fin d → Bool, ∏ i, f i (v i) := by
      apply sum_congr rfl
      intro v _
      rw [overlap, mul_sum, Real.exp_sum]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ ≤ ∏ _i : Fin d, 2 * Real.exp (t^2/2) :=
      prod_le_prod (fun i _ => sum_nonneg fun b _ => (Real.exp_pos _).le) (fun i _ => hb i)
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul, mul_div_assoc]

theorem extend_words :
  ∀ (d n : ℕ) (ρ : ℝ), 0 < ρ → 2 * (n:ℝ) < Real.exp (d * ρ^2 / 2) →
    ∀ (U : Fin n → Fin d → Bool), ∃ v : Fin d → Bool,
      ∀ i, |overlap (U i) v| ≤ d * ρ := by
  intro d n ρ hρ hn U
  let w := fun (i : Fin n) (v : Fin d → Bool) =>
    Real.exp (ρ * overlap (U i) v) + Real.exp (-ρ * overlap (U i) v)
  let E := Real.exp (d * ρ^2/2)
  have hw (i : Fin n) : (∑ v, w i v) ≤ 2 * (2^d * E) := by
    unfold w
    rw [sum_add_distrib, two_mul]
    exact add_le_add (overlap_moment d (U i) ρ)
      (by simpa [E] using overlap_moment d (U i) (-ρ))
  by_contra h
  push Not at h
  have hbad (v : Fin d → Bool) : E * E ≤ ∑ i, w i v := by
    obtain ⟨i, hi⟩ := h v
    refine le_trans ?_ (single_le_sum (f := fun j => w j v)
      (fun j _ => by unfold w; positivity) (mem_univ i))
    unfold E w
    rw [← Real.exp_add]
    rcases lt_abs.mp hi with hpos|hneg
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      nlinarith [mul_lt_mul_of_pos_left hpos hρ]
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_lt_mul_of_pos_left hneg hρ]
  have hE : 0 < E := Real.exp_pos _
  refine lt_irrefl ((2:ℝ)^d * (E * E)) ?_
  calc
    _ = ∑ _v : Fin d → Bool, E * E := by
      simp
    _ ≤ ∑ v, ∑ i, w i v := sum_le_sum (fun v _ => hbad v)
    _ = ∑ i, ∑ v, w i v := sum_comm
    _ ≤ ∑ _i : Fin n, 2 * (2^d * E) := sum_le_sum (fun i _ => hw i)
    _ = 2 * (n:ℝ) * (2^d * E) := by simp; ring
    _ < E * (2^d * E) := mul_lt_mul_of_pos_right hn (by positivity)
    _ = _ := by ring

theorem direction_dot {d : ℕ} (u v : Fin d → Bool) :
    direction u ⬝ᵥ direction v = overlap u v / d := by
  rw [dotProduct, overlap, sum_div]
  apply sum_congr rfl
  intro i _
  rw [direction, direction, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]

theorem normalized {d : ℕ} (hd : 0 < d) (u : Fin d → Bool) :
    direction u ⬝ᵥ direction u = 1 := by
  have hs (i : Fin d) : signBit (u i) * signBit (u i) = 1 := by
    cases h : u i <;> norm_num [signBit]
  rw [direction_dot]
  simp [overlap, hs, hd.ne']

theorem separated_words :
  ∀ (d N : ℕ) (ρ : ℝ), 0 < d → 0 < ρ → ρ ≤ 1/6 →
    2 * (N:ℝ) ≤ Real.exp (d * ρ^2 / 2) →
    ∃ U : Fin N → Fin d → Bool, separated ρ (fun i => direction (U i)) := by
  intro d N ρ hd hρ hr hN
  induction N with
  | zero =>
    exact ⟨fun _ _ => false,hρ,hr,fun _ => normalized hd _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hn : 2 * (n:ℝ) < Real.exp (d * ρ^2/2) := by
      push_cast at hN
      linarith
    obtain ⟨U,_,_,_,hU⟩ := ih hn.le
    obtain ⟨v,hv⟩ := extend_words d n ρ hρ hn U
    have ha (i : Fin n) : |direction (U i) ⬝ᵥ direction v| ≤ ρ := by
      rw [direction_dot, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
        div_le_iff₀ (by positivity : (0:ℝ) < d), mul_comm ρ]
      exact hv i
    refine ⟨Fin.cons v U,hρ,hr,fun _ => normalized hd _,?_⟩
    intro i j
    dsimp only
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · rename_i j
      intro _
      rw [Fin.cons_zero, Fin.cons_succ, dotProduct_comm]
      exact ha j
    · rename_i i
      intro _
      rw [Fin.cons_zero, Fin.cons_succ]
      exact ha i
    · rename_i i j
      intro h
      rw [Fin.cons_succ, Fin.cons_succ]
      exact hU i j (fun e => h (congrArg Fin.succ e))

end BanditRLProof.LinearTree
