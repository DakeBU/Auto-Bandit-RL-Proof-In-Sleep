import BanditRLProof.RL.HistoryPolicy
import BanditRLProof.RL.BoundedChain
import Mathlib.Topology.MetricSpace.Contracting

/-!
A bounded candidate and a simultaneous greedy choice constructed by contraction
on the bounded functions. This construction is independent of Theorem 1.8.
-/

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

structure Candidate (r : S × A → ℝ) (γ : ℝ) (v : S → ℝ) (q : S × A → ℝ) (f : S → A) : Prop where
  boundedV : ∃ C : ℝ, ∀ s, |v s| ≤ C
  boundedQ : ∃ C : ℝ, ∀ x, |q x| ≤ C
  update : ∀ x, r x + γ * (∫ y, v y ∂P x) = q x
  best : ∀ s, q (s, f s) = v s
  upper : ∀ s a, q (s,a) ≤ v s

variable [Countable S] [Fintype A] [MeasurableSingletonClass S]

theorem candidate_exists (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) [Nonempty A] :
    ∃ v q f, Candidate P r γ v q f := by
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := ⟨rfl⟩
  let F (v : S →ᵇ ℝ) (x : S × A) := r x + γ * ∫ y, v y ∂P x
  have ex (v : S →ᵇ ℝ) (s : S) : ∃ a, ∀ b, F v (s,b) ≤ F v (s,a) := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (fun a : A => F v (s,a)) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose f hf using ex
  have bd (v : S →ᵇ ℝ) (x : S × A) : ‖F v x‖ ≤ 1 + γ * ‖v‖ := by
    have hi : ‖∫ y, v y ∂P x‖ ≤ ‖v‖ := by
      simpa using norm_integral_le_of_norm_le_const (μ := P x) (f := ⇑v)
        (Filter.Eventually.of_forall fun y => v.norm_coe_le_norm y)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_of_nonneg (hr x).1]; exact (hr x).2
    · rw [norm_mul,Real.norm_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left hi hγ
  let T : (S →ᵇ ℝ) → (S →ᵇ ℝ) := fun v => ofNormedAddCommGroupDiscrete
    (fun s => F v (s,f v s)) (1 + γ * ‖v‖) (fun _ => bd _ _)
  have integ (v : S →ᵇ ℝ) (x : S × A) : Integrable v (P x) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖v‖
      (Filter.Eventually.of_forall fun y => v.norm_coe_le_norm y)
  have oneSide (v w : S →ᵇ ℝ) (s : S) : T v s - T w s ≤ γ * dist v w := by
    let x := (s,f v s)
    have hi : ‖∫ y, v y - w y ∂P x‖ ≤ dist v w := by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
        (μ := P x) (f := fun y => v y - w y) (C := dist v w)
        (Filter.Eventually.of_forall fun y => by
          rw [← dist_eq_norm]
          exact dist_coe_le_dist y)
    rw [integral_sub (integ v x) (integ w x),Real.norm_eq_abs] at hi
    have hu := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hi) hγ
    refine (sub_le_sub_left (hf w s (f v s)) (F v x)).trans ?_
    change F v x - F w x ≤ _
    unfold F
    linarith
  have ct : ContractingWith ⟨γ,hγ⟩ T := by
    refine ⟨hlt,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (T v) (T w) ≤ γ * dist v w
    apply (BoundedContinuousFunction.dist_le (mul_nonneg hγ dist_nonneg)).2
    intro s
    rw [Real.dist_eq,abs_le]
    have h := oneSide w v s
    rw [dist_comm w v] at h
    exact ⟨by linarith,oneSide v w s⟩
  let v := ContractingWith.fixedPoint T ct
  have fixed (s : S) : F v (s,f v s) = v s :=
    congrArg (fun u : S →ᵇ ℝ => u s) (show T v = v from ct.fixedPoint_isFixedPt)
  refine ⟨⇑v,F v,f v,⟨‖v‖,fun s => ?_⟩,⟨1+γ*‖v‖,fun x => ?_⟩,fun _ => rfl,
    fixed,fun s a => (hf v s a).trans_eq (fixed s)⟩
  · exact (Real.norm_eq_abs _).symm.trans_le (v.norm_coe_le_norm s)
  · exact (Real.norm_eq_abs _).symm.trans_le (bd v x)

end BanditRLProof.DiscountedRL
