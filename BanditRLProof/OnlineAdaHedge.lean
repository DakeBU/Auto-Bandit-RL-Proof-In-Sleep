import BanditRLProof.OnlineMixCharge
import BanditRLProof.OnlineGapRecurrence
/-!
Orabona v10, Algorithm 7.3 and the regret bounds on printed pp. 113–114.
Index T of the scale sequence is the book’s multiplier for round T plus one.
-/

open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
open BanditRL.OnlineAdaptiveEnergy
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

/-- Vector of negative cumulative losses strictly before decision i. -/
def adaScore {d : ℕ} (g : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | i+1 => adaScore g i - g i

/-- Regularizer multiplier for decision i, initialized to zero. -/
def adaScale {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => adaScale α g i + mixCharge (adaScale α g i) (adaScore g i) (g i) / α^2

/-- Prediction before observing feedback at index i. -/
def adaPlay {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ) :=
  mixPoint (adaScale α g i) (adaScore g i)

theorem ada_history {d : ℕ} (g : ℕ → Fin d → ℝ) (i : ℕ) (j : Fin d) :
    adaScore g i j = -(∑ k ∈ range i, g k j) := by
  induction i with
  | zero => simp [adaScore]
  | succ i ih => rw [adaScore, Pi.sub_apply, ih, sum_range_succ]; ring

theorem ada_invariant {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (ha : 0 < α)
    (i : ℕ) :
    0 ≤ adaScale α g i ∧
    (adaScale α g i = 0 ↔ ∀ k < i, ∀ j l, g k j = g k l) ∧
    (adaScale α g i = 0 → ∀ j l, adaScore g i j = adaScore g i l) := by
  induction i with
  | zero => simp [adaScale,adaScore]
  | succ i ih =>
    obtain ⟨hn,ht,hf⟩ := ih
    have hc := charge_bounds _ _ (g i) hn hf
    have hp : 0 < α^2 := by positivity
    have hd := div_nonneg hc.1 hp.le
    have he : adaScale α g (i+1) = 0 ↔
        adaScale α g i = 0 ∧ ∀ j l, g i j = g i l := by
      rw [adaScale,add_eq_zero_iff_of_nonneg hn hd,div_eq_zero_iff,or_iff_left hp.ne']
      exact and_congr_right fun h => hc.2.2.2 h
    refine ⟨by rw [adaScale]; exact add_nonneg hn hd, ?_, ?_⟩
    · rw [he,ht]
      constructor
      · rintro ⟨h,h'⟩ k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hh|rfl
        · exact h _ hh
        · exact h'
      · exact fun h => ⟨fun k hk => h k (by omega), h i (by omega)⟩
    · intro hz j l
      obtain ⟨h,h'⟩ := he.mp hz
      rw [adaScore, Pi.sub_apply, Pi.sub_apply,hf h j l,h' j l]

theorem ada_caps {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (ha : 0 < α)
    (i : ℕ) :
    let L := adaScale α g
    L i ≤ L (i+1) ∧ L (i+1) ≤ L i + 2 * ‖g i‖ / α^2 ∧
      (0 < L i → L (i+1) ≤ L i + ‖g i‖^2 / (2 * L i * α^2)) := by
  have hi := ada_invariant α g ha i
  have hc := charge_bounds _ _ (g i) hi.1 hi.2.2
  dsimp only
  rw [adaScale]
  refine ⟨le_add_of_nonneg_right (div_nonneg hc.1 (sq_nonneg _)),
    add_le_add_right (div_le_div_of_nonneg_right hc.2.1 (sq_nonneg _)) _, ?_⟩
  intro h
  rw [← div_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (hc.2.2.1 h) (sq_nonneg _)) _

theorem ada_sum {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ) :
    adaScale α g T =
      (∑ k ∈ range T, mixCharge (adaScale α g k) (adaScore g k) (g k)) / α^2 := by
  induction T with
  | zero => simp [adaScale]
  | succ i ih =>
    rw [adaScale, sum_range_succ, add_div, ← ih]

theorem ada_trace :
  ∀ {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ), 0 < α →
    let L := adaScale α g
    let x := adaPlay α g
    Monotone L ∧ ∀ i, 0 ≤ L i ∧ x i ∈ nonnegativeMassSimplex d 1 ∧
      (∀ j, adaScore g i j = -(∑ k ∈ range i, g k j)) ∧
      (L i = 0 ↔ ∀ k < i, ∀ j l, g k j = g k l) ∧
      (L i = 0 → ∀ j, x i j = 1/(d:ℝ)) ∧
      (0 < L i → ∀ j, x i j = softmaxProbability (fun l => adaScore g i l / L i) j) ∧
      L i = (∑ k ∈ range i, mixCharge (L k) (adaScore g k) (g k)) / α^2 := by
  intro d _ α g ha L x
  refine ⟨monotone_nat_of_le_succ fun i => (ada_caps α g ha i).1, ?_⟩
  intro i
  have hi := ada_invariant α g ha i
  refine ⟨hi.1,(mix_mass _ _).1,ada_history g i,hi.2.1,?_,?_,ada_sum α g i⟩
  · intro h j
    change L i = 0 at h
    change mixPoint (L i) (adaScore g i) j = _
    rw [mixPoint,if_pos h]
  · intro h j
    change mixPoint (L i) (adaScore g i) j = _
    rw [mixPoint,if_neg h.ne']

theorem ada_potential {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (ha : 0 < α)
    (T : ℕ) :
    let L := adaScale α g
    (∑ i ∈ range T, ∑ j, g i j * adaPlay α g i j) +
      (mixValue (L T) (adaScore g T) - L T * Real.log d) ≤ α^2 * L T := by
  dsimp only
  induction T with
  | zero => simp [adaScale,adaScore,mixValue]
  | succ i ih =>
    have hv := centered_decrease _ _ (adaScore g (i+1)) (ada_invariant α g ha i).1
      (ada_caps α g ha i).1
    have hc := mix_difference _ (adaScore g i) (g i) (ada_invariant α g ha i).1
    have hs : α^2 * adaScale α g (i+1) = α^2 * adaScale α g i +
        mixCharge (adaScale α g i) (adaScore g i) (g i) := by
      rw [adaScale,mul_add,mul_div_cancel₀ _ (by positivity : α^2 ≠ 0)]
    rw [adaScore] at hv
    rw [adaScore,sum_range_succ,hs]
    unfold adaPlay at *
    linarith only [ih,hv,hc]

theorem ada_data {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ)
    (ha : 0 < α) (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    (∑ i ∈ range T, ∑ j, g i j * (adaPlay α g i j - u j)) ≤
      (entropy u + Real.log d + α^2) * adaScale α g T := by
  have hm := (mix_maximum _ (adaScore g T) (ada_invariant α g ha T).1).1.2 ⟨u,hu,rfl⟩
  have he : (∑ j, adaScore g T j * u j) = -(∑ i ∈ range T, ∑ j, g i j * u j) := by
    simp only [ada_history, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  dsimp only at hm
  rw [he] at hm
  have hp := ada_potential α g ha T
  dsimp only at hp
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hm,hp]

theorem ada_bounds :
  ∀ {d : ℕ} [NeZero d] (α : ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ), 0 < α →
    ∀ u ∈ nonnegativeMassSimplex d 1,
      let R := ∑ i ∈ range T, ∑ j, g i j * (adaPlay α g i j - u j)
      let B := entropy u + Real.log d
      R ≤ (B + α^2) * adaScale α g T ∧
      R ≤ (B / α^2 + 1) * Real.sqrt ((4 + α^2) * ∑ i ∈ range T, ‖g i‖^2) := by
  intro d _ α g T ha u hu R B
  have h : R ≤ (B + α^2) * adaScale α g T := ada_data α g T ha u hu
  refine ⟨h, h.trans ?_⟩
  have hp := parameter_bound (fun i => ‖g i‖) (adaScale α g) α T ha rfl
    (fun i _ => ⟨norm_nonneg _,ada_caps α g ha i⟩)
  have hb : 0 ≤ B := (entropy_range u hu).1
  calc
    _ = (B / α^2 + 1) * (α^2 * adaScale α g T) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem ada_tuned :
  ∀ {d : ℕ} [NeZero d] (g : ℕ → Fin d → ℝ) (T : ℕ), 1 < d →
    ∀ u ∈ nonnegativeMassSimplex d 1,
      (∑ i ∈ range T, ∑ j, g i j * (adaPlay (Real.sqrt (Real.log d)) g i j - u j)) ≤
        2 * Real.sqrt ((4 + Real.log d) * ∑ i ∈ range T, ‖g i‖^2) := by
  intro d _ g T hd u hu
  have hl : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
  have ha := Real.sqrt_pos.2 hl
  have h := (ada_bounds _ g T ha u hu).2
  rw [Real.sq_sqrt hl.le] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have he := (div_le_one hl).mpr (show entropy u + Real.log d ≤ Real.log d by
    linarith only [(entropy_range u hu).2])
  linarith only [he]

end BanditRL.OnlineEntropy.KLBoundary
