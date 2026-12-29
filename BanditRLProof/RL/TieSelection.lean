import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Agarwal et al., June 27, 2026. A tie rule for testing the scope of Lemma A.19(2), pp. 96 and 197–198.
A single measurable function of the common score can realize every binary labeling.
-/

open MeasureTheory Set

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- The positive state index divided by the number of states. -/
def level (n : ℕ) (s : Fin n) : ℝ := ((s.val:ℝ)+1)/n

theorem score_selection :
  ∀ (n : ℕ) [NeZero n],
    ∃ τ : ℝ → Bool, Measurable τ ∧
      ∀ h : Fin n → Bool, ∃ w : ℝ, w ∈ Icc 0 1 ∧
        ∀ s, τ (w * level n s) = h s := by
  classical
  intro n hn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn' : (0 : ℝ) < n := by linarith
  let I := Ioo (1/2:ℝ) (((n:ℝ)+1)/(2*n))
  have hI : I.Infinite := Set.Ioo_infinite ((lt_div_iff₀ (by positivity : (0:ℝ) < 2*n)).2 (by linarith))
  letI : Infinite ↥I := hI.to_subtype
  let e : (Fin n → Bool) ↪ ↥I :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding ↥I))
  let f := fun q : (Fin n → Bool) × Fin n => (e q.1).val * level n q.2
  have bounds (h : Fin n → Bool) (s : Fin n) :
      ((s.val:ℝ)+1)/2 < f (h,s) * n ∧ f (h,s) * n < ((s.val:ℝ)+2)/2 := by
    obtain ⟨hl,hu⟩ := (e h).property
    have hupper := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*n)).1 hu
    have hs : (s.val:ℝ)+1 ≤ n := by exact_mod_cast s.isLt
    have ht : (0:ℝ) < (s.val:ℝ)+1 := by positivity
    have hfn : f (h,s) * n = (e h).val * ((s.val:ℝ)+1) := by
      simp only [f, level, mul_assoc, div_mul_cancel₀ _ hn'.ne']
    rw [hfn]
    constructor
    · nlinarith [mul_lt_mul_of_pos_right hl ht]
    · nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hl.le)]
  have earlier (h k : Fin n → Bool) (s t : Fin n) (hst : s.val < t.val) :
      f (h,s) ≠ f (k,t) := by
    have hstep : (s.val:ℝ)+1 ≤ t.val := by exact_mod_cast hst
    intro he
    have := (bounds h s).2
    rw [he] at this
    linarith [(bounds k t).1]
  have inj : Function.Injective f := by
    rintro ⟨h,s⟩ ⟨k,t⟩ he
    have hst : s = t := by
      rcases lt_trichotomy s.val t.val with hs|hs|hs
      · exact (earlier h k s t hs he).elim
      · exact Fin.ext hs
      · exact (earlier k h t s hs he.symm).elim
    subst t
    have ht : 0 < level n s := by unfold level; positivity
    have hval : (e h).val = (e k).val := mul_right_cancel₀ ht.ne' he
    rw [e.injective (Subtype.ext hval)]
  let U := f '' {q | q.1 q.2 = true}
  have hU : U.Finite := (Set.toFinite _).image _
  refine ⟨fun y => if y ∈ U then true else false,
    Measurable.ite hU.measurableSet measurable_const measurable_const, ?_⟩
  intro h
  obtain ⟨hl,hu⟩ := (e h).property
  have hupper := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*n)).1 hu
  refine ⟨(e h).val, ⟨by linarith, ?_⟩, ?_⟩
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*n by positivity)
    linarith
  · intro s
    change (if f (h,s) ∈ U then true else false) = h s
    have hmem : f (h,s) ∈ U ↔ h s = true := inj.mem_set_image
    simp only [hmem]
    cases h s <;> simp

end BanditRLProof.RL.UniformLoss
