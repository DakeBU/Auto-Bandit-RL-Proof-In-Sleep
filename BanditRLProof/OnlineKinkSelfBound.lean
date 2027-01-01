import BanditRLProof.OnlineKinkEnergy

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.28, pp. 43–44.
Prove nondifferentiability and the coefficient nine with the usual real norm. The lower bound on any coefficient is an additional conclusion.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem shifted_nondifferentiable :
    ¬ DifferentiableAt ℝ shiftedKink 2 := by
  intro h
  have ha : DifferentiableAt ℝ (fun x : ℝ => |x-2|) 2 := by
    have he : (fun x : ℝ => |x-2|) = fun x => shiftedKink x - 1/2 * x^2 := by
      ext x
      unfold shiftedKink
      ring
    rw [he]
    exact h.sub (by fun_prop)
  have hb : DifferentiableAt ℝ (fun x : ℝ => |x-2|) ((0:ℝ)+2) := by simpa using ha
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def,add_sub_cancel_right] using
    hb.comp (0:ℝ) (show DifferentiableAt ℝ (fun x : ℝ => x+2) 0 by fun_prop)

theorem example_4_28 :
    SelfBoundedOn (fun x : ℝ => ‖x‖) (fun z => (shiftedKink z : EReal)) univ 9 := by
  rw [self_euclidean]
  refine ⟨⟨fun _ => EReal.coe_ne_bot _, 1, _, rfl⟩, ⟨3/2,?_⟩, ?_, ?_⟩
  · intro x
    rw [← shifted_floor]
    exact iInf_le _ x
  · intro x _
    rw [shifted_support]
    split_ifs
    · exact singleton_nonempty _
    · exact nonempty_Icc.mpr (by norm_num)
    · exact singleton_nonempty _
  · intro x _ g hg
    rw [shifted_floor, EReal.toReal_coe,EReal.toReal_coe,Real.norm_eq_abs,sq_abs]
    convert shifted_energy x g hg using 1
    ring

theorem shifted_sharp (s : ℝ)
    (hs : SelfBoundedOn (fun x : ℝ => ‖x‖) (fun z => (shiftedKink z : EReal)) univ s) :
    9 ≤ s := by
  rw [self_euclidean] at hs
  have hm : (3 : ℝ) ∈ SourceSubdifferential (fun z => (shiftedKink z : EReal)) 2 := by
    rw [shifted_support]
    norm_num
  have h := hs.2.2.2 2 (mem_univ _) 3 hm
  rw [shifted_floor,EReal.toReal_coe,EReal.toReal_coe] at h
  norm_num [shiftedKink] at h
  linarith

end BanditRL.OnlineSmallLoss
