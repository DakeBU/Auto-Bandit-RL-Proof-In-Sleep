import BanditRLProof.RL.LinUCBRegret

open MeasureTheory Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB

namespace Tests.LinUCBRegretCanary

theorem clipping_transition :
    min (2 * Real.sqrt 4 * (1/2)) 2 = 2 ∧
      2 * Real.sqrt 1 * min (1/2) 1 < (3:ℝ)/2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [h]
  norm_num

theorem constant_action (x : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ)
    (hx : follows {0} 1 (fun _ => 1) x r) (T : ℕ) :
    (∑ t ∈ Finset.range T, (lossAt 0 0 x t)^2) ≤ 8 * 1 * logCost 1 T 1 0 := by
  refine total {0} 1 0 (fun _ => 1) x r 0 0 T zero_lt_one zero_lt_one hx
    (by simp) (by simp) (by simp) ?_ monotone_const (fun _ => le_rfl) ?_
  · intro y _
    simp
  · intro t _
    have hz : ∀ i, x i = 0 := fun i => (hx i).1
    have he : finiteHorizonResponseVector (fun i (_ : Unit) => x i)
        (fun i (_ : Unit) => r i) t () = 0 := by
      ext j; simp [finiteHorizonResponseVector,hz]
    simp only [covered,finiteHorizonRidgeEstimate,he]
    simp [region]

theorem clipped_unit : (2:ℝ)^2 ≤ 4 * 1 * min ((3:ℝ)^2) 1 :=
  square_clip 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Tests.LinUCBRegretCanary
