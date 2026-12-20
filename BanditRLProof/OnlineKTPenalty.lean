import BanditRLProof.OnlineLeaderBalance
import BanditRLProof.OnlineKTOCO
/-!
Orabona v10, pp. 213–215, Remark 13.8 and Algorithm 7.2 on p. 105.
This construction uses past linearizations. The regret bound transfers
from the scalar KT theorem by equality of predictions.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineLearning BanditRL.OnlineLearning.Leader
noncomputable section
namespace BanditRL.OnlineKT

/-- A quadratic regularizer chosen from past slopes and current wealth. -/
def penalty (ε L : ℝ) (g : ℕ → ℝ) (t : ℕ) (z : ℝ) : ℝ :=
  L * ((t:ℝ)+1) / (2 * ktWealth ε (fun i => -g i/L) t) * z^2

/-- Linearized loss with the additive constant removed. -/
def tangent (g : ℕ → ℝ) (i : ℕ) (z : ℝ) : EReal := ((g i*z : ℝ) : EReal)

section
variable {ε L : ℝ} {g : ℕ → ℝ} {t T : ℕ}

/-- Bounded slopes and positive initial capital keep every prefix solvent. -/
theorem solvent (he : 0 < ε) (hl : 0 < L) (hg : ∀ i < t, |g i| ≤ L) :
    0 < ktWealth ε (fun i => -g i/L) t := by
  by_cases h : t = 0
  · subst t; simpa [ktWealth] using he
  have hc (i : ℕ) (hi : i < t) : |(-g i/L)| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos hl,div_le_iff₀ hl,one_mul]
    exact hg i hi
  obtain ⟨a,b⟩ := ktWealth_two_step ε he (fun i => -g i/L) t (by omega) hc
  exact (mul_pos he (Real.exp_pos _)).trans_le (b.trans a)

/-- The regularizer at t does not read the current slope. -/
theorem penalty_past (ε L : ℝ) (g h : ℕ → ℝ) (t : ℕ) (e : ∀ i < t, g i = h i) :
    penalty ε L g t = penalty ε L h t := by
  have s : ∑ i ∈ range t, g i/L * ktPredict ε L g i =
      ∑ i ∈ range t, h i/L * ktPredict ε L h i := by
    refine sum_congr rfl ?_
    intro i hi
    have u := mem_range.mp hi
    rw [e i u,ktPredict_past ε L g h i (fun j hj => e j (hj.trans u))]
  funext z
  unfold penalty
  rw [ktWealth_linear,ktWealth_linear,s]

end

section

/-- Recover the real objective for a linear loss stream. -/
theorem linear_obj (ψ : ℕ → ℝ → ℝ) (g : ℕ → ℝ) (t : ℕ) (z : ℝ) :
    obj ψ (tangent g) t z = ((ψ t z + (∑ i ∈ range t, g i)*z : ℝ) : EReal) := by
  rw [obj,EReal.coe_add]
  congr 1
  induction t with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,add_mul,EReal.coe_add,ih]; rfl

/-- Completing the square identifies the unique minimizer on the line. -/
theorem square_choices (ψ : ℕ → ℝ → ℝ) (g : ℕ → ℝ) (t : ℕ)
    {a p : ℝ} (ha : 0 < a) (hq : ∀ z, ψ t z = a*z^2)
    (he : 2*a*p = -(∑ i ∈ range t, g i)) :
    choices Set.univ ψ (tangent g) t = {p} := by
  have e (z : ℝ) :
      ψ t z + (∑ i ∈ range t, g i)*z =
      ψ t p + (∑ i ∈ range t, g i)*p + a*(z-p)^2 := by
    rw [hq,hq,show (∑ i ∈ range t, g i) = -(2*a*p) by linarith]
    ring
  ext z
  simp only [choices,Set.mem_setOf_eq,Set.mem_univ,true_and,Set.mem_singleton_iff,
    forall_const,linear_obj,EReal.coe_le_coe_iff]
  constructor
  · intro h
    by_contra hn
    have hl := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith only [h p,e z,hl]
  · rintro rfl u
    linarith only [e u,mul_nonneg ha.le (sq_nonneg (u-z))]

end

section

/-- Remark 13.8. KT solves an adaptive linearized FTRL problem at each round. -/
theorem representation :
  ∀ (ε L : ℝ), 0 < ε → 0 < L → ∀ (g : ℕ → ℝ) (t : ℕ),
    (∀ i < t, |g i| ≤ L) →
    0 < ktWealth ε (fun i => -g i/L) t ∧
    (∀ h : ℕ → ℝ, (∀ i < t, g i = h i) → penalty ε L g t = penalty ε L h t) ∧
    choices Set.univ (penalty ε L g) (tangent g) t = {ktPredict ε L g t} := by
  intro ε L he hl g t hg
  have hw := solvent he hl hg
  refine ⟨hw,fun h => penalty_past ε L g h t,?_⟩
  apply square_choices _ _ _ (a := L*((t:ℝ)+1)/(2*ktWealth ε (fun i => -g i/L) t))
    (by positivity) (fun z => rfl)
  rw [ktPredict_update,← ktWealth_linear]
  generalize ktWealth ε (fun i => -g i/L) t = W at *
  field_simp

/-- Transfer the existing KT estimate to every trajectory of these minimizations. -/
theorem penalty_regret :
  ∀ (ε L : ℝ), 0 < ε → 0 < L → ∀ (loss : ℕ → ℝ → ℝ) (x g : ℕ → ℝ) (T : ℕ),
    1 ≤ T → play Set.univ (penalty ε L g) (tangent g) x T →
    (∀ t < T, g t ∈ SourceSubdifferential (fun z => (loss t z : EReal)) (x t)) →
    (∀ t < T, |g t| ≤ L) →
    ∀ u : ℝ, comparatorRegret loss x u T ≤
      |u| * L * Real.sqrt (2 * (T : ℝ) *
        Real.log (1 + Real.exp 1 * |u| * (T : ℝ) / ε)) + ε * L := by
  intro ε L he hl loss x g T ht hx hg hb u
  have h (t : ℕ) (h : t < T) : x t = ktPredict ε L g t := by
    have m := hx t h
    rw [(representation ε L he hl g t (fun i hi => hb i (hi.trans h))).2.2] at m
    exact m
  have e := ktPredict_regret ε L he hl loss g T ht
    (fun t a => by rw [← h t a]; exact hg t a) hb u
  have k : ∑ i ∈ range T, loss i (x i) = ∑ i ∈ range T, loss i (ktPredict ε L g i) :=
    sum_congr rfl (fun i hi => congrArg (loss i) (h i (mem_range.mp hi)))
  rw [comparatorRegret,k]
  exact e

end

end BanditRL.OnlineKT
