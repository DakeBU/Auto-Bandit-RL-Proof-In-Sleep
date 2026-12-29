import BanditRLProof.RL.LinUCBRegion
import BanditRLProof.RL.LinUCBPotential

/-!
Agarwal et al., June 27, 2026, Sections 5.3–5.3.1, pp. 69–71. The final comparison in Lemma 5.10 uses monotonicity
from Proposition 5.8. Confidence on the observed prefix remains a hypothesis.
-/

open MeasureTheory Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- Confidence membership at a given time using the ridge estimate on strictly earlier data. -/
def covered {d : ℕ} (l : ℝ) (b : ℕ → ℝ) (x : ℕ → Fin d → ℝ) (r : ℕ → ℝ)
    (u : Fin d → ℝ) (t : ℕ) : Prop :=
  u ∈ region (regularizedPrefixFeatureGram l x t)
    (finiteHorizonRidgeEstimate (Matrix.scalar (Fin d) l)
      (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) t ()) (b t)

/-- Instantaneous pseudo-regret relative to a fixed maximizing action. -/
def lossAt {d : ℕ} (u a : Fin d → ℝ) (x : ℕ → Fin d → ℝ) (t : ℕ) : ℝ :=
  u ⬝ᵥ a - u ⬝ᵥ x t

theorem transfer_clip (w p q : ℝ) (hw : 0 ≤ w) (hp : 1 ≤ p) (hpq : p ≤ q) :
    min (2 * p * w) 2 = 2 * min (p * w) 1 ∧
      2 * min (p * w) 1 ≤ 2 * q * min w 1 := by
  constructor
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_one, mul_assoc]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases le_total w 1 with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hpq hw)
    · rw [min_eq_right h, mul_one]
      exact (min_le_right _ _).trans (hp.trans hpq)

theorem clipped :
  ∀ {d : ℕ} (D : Set (Fin d → ℝ)) (l : ℝ) (b : ℕ → ℝ) (x : ℕ → Fin d → ℝ)
    (r : ℕ → ℝ) (u a : Fin d → ℝ) (t T : ℕ), 0 < l → follows D l b x r →
    (∀ y ∈ D, |u ⬝ᵥ y| ≤ 1) → a ∈ D → IsMaxOn (fun y => u ⬝ᵥ y) D a →
    t < T → covered l b x r u t → 1 ≤ b t → Monotone b →
    let w := widthAt l x t
    let g := lossAt u a x t
    0 ≤ g ∧ g ≤ min (2 * Real.sqrt (b t) * w) 2 ∧
      min (2 * Real.sqrt (b t) * w) 2 = 2 * min (Real.sqrt (b t) * w) 1 ∧
      2 * min (Real.sqrt (b t) * w) 1 ≤ 2 * Real.sqrt (b T) * min w 1 := by
  intro d D l b x r u a t T hl hx hu ha hbest ht hc hb hm w g
  let V := regularizedPrefixFeatureGram l x t
  let m := finiteHorizonRidgeEstimate (Matrix.scalar (Fin d) l)
    (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) t ()
  have hp : V.PosDef := regularizedPrefixFeatureGram_posDef l hl x t
  have h1 := (abs_le.mp (band V hp m u a (b t) hc)).2
  have h2 := (abs_le.mp (band V hp m u (x t) (b t) hc)).1
  rw [sub_dotProduct] at h1 h2
  have hs := (hx t).2 ha
  change m ⬝ᵥ a + Real.sqrt (b t) * confidenceWidth V a ≤ m ⬝ᵥ x t + Real.sqrt (b t) * w at hs
  change -(Real.sqrt (b t) * w) ≤ _ at h2
  refine ⟨sub_nonneg.mpr (hbest (hx t).1), le_min ?_ ?_,
    transfer_clip w _ _ (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hb)
      (Real.sqrt_le_sqrt (hm ht.le))⟩
  · change u ⬝ᵥ a - u ⬝ᵥ x t ≤ _
    linarith only [h1,h2,hs]
  · change u ⬝ᵥ a - u ⬝ᵥ x t ≤ _
    linarith only [(abs_le.mp (hu a ha)).2,(abs_le.mp (hu _ (hx t).1)).1]

theorem square_clip (w z b : ℝ) (hw : 0 ≤ w) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (h : z ≤ 2 * Real.sqrt b * min w 1) :
    z^2 ≤ 4 * b * min (w^2) 1 := by
  have he : (min w 1)^2 = min (w^2) 1 := by
    rcases le_total w 1 with hl|hl
    · rw [min_eq_left hl, min_eq_left (by nlinarith : w^2 ≤ 1)]
    · rw [min_eq_right hl, min_eq_right (by nlinarith : 1 ≤ w^2), one_pow]
  have hh := pow_le_pow_left₀ hz h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hb, he] at hh
  norm_num at hh
  exact hh

theorem total :
  ∀ {d : ℕ} (D : Set (Fin d → ℝ)) (l B : ℝ) (b : ℕ → ℝ) (x : ℕ → Fin d → ℝ)
    (r : ℕ → ℝ) (u a : Fin d → ℝ) (T : ℕ), 0 < d → 0 < l →
    follows D l b x r → (∀ y ∈ D, |u ⬝ᵥ y| ≤ 1) → (∀ y ∈ D, y ⬝ᵥ y ≤ B^2) →
    a ∈ D → IsMaxOn (fun y => u ⬝ᵥ y) D a → Monotone b → (∀ t, 1 ≤ b t) →
    (∀ t < T, covered l b x r u t) →
    (∑ t ∈ Finset.range T, (lossAt u a x t)^2) ≤ 8 * b T * logCost d T l B := by
  intro d D l B b x r u a T hd hl hx hu hB ha hbest hm hb hc
  have ht : 0 ≤ b T := le_trans zero_le_one (hb T)
  have hs := (potential l B x T hd hl (fun t _ => hB _ (hx t).1)).2.2
  calc
    _ ≤ ∑ t ∈ Finset.range T, 4 * b T * min ((widthAt l x t)^2) 1 := by
      refine Finset.sum_le_sum ?_
      intro t h
      have hlt := Finset.mem_range.mp h
      obtain ⟨h0,h1,he,h2⟩ := clipped D l b x r u a t T hl hx hu ha hbest hlt (hc t hlt)
        (hb t) hm
      exact square_clip _ _ _ (Real.sqrt_nonneg _) h0 ht (h1.trans (he.le.trans h2))
    _ ≤ 4 * b T * (2 * logCost d T l B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end BanditRLProof.RL.LinUCB
