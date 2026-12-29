import BanditRLProof.OnlineGibbs
import BanditRLProof.OnlineLeaderBalance
import BanditRLProof.OnlineAdaptiveEnergy
/-!
Orabona v10, Section 7.5 and Equation (7.4), printed pp. 109-110.
The current scale multiplies negative entropy on the closed simplex.
Bound the chosen support vectors explicitly in the sup norm.
-/

open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
open BanditRL.OnlineLearning.Leader
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

/-- Strictly earlier negative cumulative feedback divided by the current regularization scale. -/
def egScores {d : ℕ} (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ) (j : Fin d) : ℝ :=
  -(∑ k ∈ range i, g k j) / a i

/-- The shared bandit softmax law evaluated at the entropic leader scores. -/
def egPredict {d : ℕ} (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ) : Fin d → ℝ :=
  softmaxProbability (egScores a g i)

/-- Square-root regularization scale at zero-based decision i. -/
def egScale (α L : ℝ) (i : ℕ) : ℝ := α * L * Real.sqrt ((i:ℝ)+1)

section
variable {d : ℕ} [NeZero d]

theorem eg_mass (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ) :
    egPredict a g i ∈ nonnegativeMassSimplex d 1 ∧ ∀ j, 0 < egPredict a g i j :=
  ⟨softmax_mass _,softmaxProbability_pos _⟩

omit [NeZero d] in
theorem history_scores (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ) (ha : 0 < a i)
    (u : Fin d → ℝ) :
    a i * (∑ j, egScores a g i j * u j) = -(∑ k ∈ range i, ∑ j, g k j * u j) := by
  rw [Finset.mul_sum,Finset.sum_comm (s := range i),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [egScores,← Finset.sum_mul]
  field_simp

theorem scaled_gap (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ) (ha : 0 < a i)
    (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    a i * finiteKL u (egPredict a g i) =
      a i * entropy u - a i * entropy (egPredict a g i) -
        ∑ k ∈ range i, ∑ j, g k j * (egPredict a g i j - u j) := by
  let p := egPredict a g i
  have hm := eg_mass a g i
  have hz : finiteKL p p = 0 := (closed_comparator p p hm.1 hm.2 hm.1.2).2.mpr rfl
  have hp : Real.log (softmaxDenominator (egScores a g i)) -
      ((∑ j, egScores a g i j * p j) - entropy p) = 0 :=
    (log_gap (egScores a g i) p hm.1).trans hz
  change a i * finiteKL u (softmaxProbability (egScores a g i)) =
    a i * entropy u - a i * entropy p - ∑ k ∈ range i, ∑ j, g k j * (p j - u j)
  rw [← log_gap _ _ hu,sub_eq_zero.mp hp]
  simp only [mul_sub,history_scores a g i ha,Finset.sum_sub_distrib]
  ring
end

section
variable {d : ℕ} [NeZero d]

theorem entropy_range (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    0 ≤ entropy u + Real.log d ∧ entropy u ≤ 0 := by
  constructor
  · have h := (closed_comparator u _ hu (softmaxProbability_pos (fun _ => 0))
      (softmaxProbability_sum _)).1
    have hn := le_trans (by positivity) h
    rw [← log_gap _ _ hu] at hn
    simp [softmaxDenominator] at hn
    linarith
  · apply Finset.sum_nonpos
    intro i _
    exact Real.mul_log_nonpos (hu.1 i)
      ((Finset.single_le_sum (f := u) (fun j _ => hu.1 j) (Finset.mem_univ i)).trans_eq hu.2)

omit [NeZero d] in
theorem entropy_cost (u p g : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1)
    (hp : ∀ j, 0 < p j) (sp : (∑ j, p j) = 1) (a : ℝ) (ha : 0 < a) :
    (∑ j, g j * (p j-u j)) - a * finiteKL u p ≤ ‖g‖^2 / (2*a) := by
  let D := ∑ j, |u j-p j|
  have h : (∑ j, g j * (p j-u j)) ≤ ‖g‖ * D := by
    unfold D
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm g j) (abs_nonneg _)
  have hk : D^2/2 ≤ finiteKL u p := boundary_lower u p hu hp sp
  apply le_trans (sub_le_sub h (mul_le_mul_of_nonneg_left hk ha.le))
  rw [le_div_iff₀ (by positivity : 0 < 2*a)]
  nlinarith [sq_nonneg (‖g‖ - a*D)]
end

section
variable {d : ℕ} [NeZero d]

theorem eg_choice :
  ∀ {d : ℕ} [NeZero d] (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (i : ℕ), 0 < a i →
    choices (nonnegativeMassSimplex d 1) (fun k z => a k * entropy z)
      (fun k z => ((∑ j, g k j * z j : ℝ) : EReal)) i = {egPredict a g i} := by
  intro d _ a g i ha
  let θ := egScores a g i
  let F := fun z => (∑ j, θ j * z j) - entropy z
  have he (z : Fin d → ℝ) : obj (fun k x => a k * entropy x)
      (fun k x => ((∑ j, g k j * x j : ℝ) : EReal)) i z =
      ((-(a i * F z) : ℝ) : EReal) := by
    simp only [obj,← sum_cast,← EReal.coe_add,F,θ,mul_sub,history_scores a g i ha]
    congr 1
    ring
  change _ = {softmaxProbability θ}
  rw [← (gibbs_maximum θ).2.1]
  ext z
  simp only [choices,Set.mem_setOf_eq,isMaxOn_iff,he,EReal.coe_le_coe_iff,
    neg_le_neg_iff,mul_le_mul_iff_right₀ ha,F]

theorem entropy_transfer :
  ∀ {d : ℕ} [NeZero d] (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ) (cost : ℕ → ℝ),
    0 < T → (∀ i < T, 0 < a i) → Monotone a →
    (∀ i < T, ∀ u ∈ nonnegativeMassSimplex d 1,
      (∑ j, g i j * (egPredict a g i j - u j)) -
        a i * finiteKL u (egPredict a g i) ≤ cost i) →
    ∀ u ∈ nonnegativeMassSimplex d 1,
      (∑ i ∈ range T, ∑ j, g i j * (egPredict a g i j - u j)) ≤
        a (T-1) * (entropy u + Real.log d) +
          ∑ i ∈ range T, cost i := by
  intro d _ a g T cost hT ha hm hcost
  induction T with
  | zero => omega
  | succ n ih =>
    intro u hu
    let p := egPredict a g n
    have hp := eg_mass a g n
    have hn := ha n (by omega)
    have prev : (∑ i ∈ range n, ∑ j, g i j * (egPredict a g i j - p j)) ≤
        a n * (entropy p + Real.log d) + ∑ i ∈ range n, cost i := by
      by_cases h : n = 0
      · rw [h] at hn ⊢
        simpa using mul_nonneg hn.le (entropy_range p hp.1).1
      exact (ih (by omega) (fun i hi => ha i (by omega)) (fun i hi => hcost i (by omega)) p hp.1).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hm (by omega)) (entropy_range p hp.1).1) le_rfl)
    have iden : (∑ i ∈ range n, ∑ j, g i j * (egPredict a g i j - u j)) =
        (∑ i ∈ range n, ∑ j, g i j * (egPredict a g i j - p j)) +
        ∑ i ∈ range n, ∑ j, g i j * (p j - u j) := by
      simp only [← Finset.sum_add_distrib,← mul_add,sub_add_sub_cancel]
    have hg : a n * finiteKL u p = a n * entropy u - a n * entropy p -
        ∑ i ∈ range n, ∑ j, g i j * (p j - u j) := scaled_gap a g n hn u hu
    have hc := hcost n (by omega) u hu
    change (∑ j, g n j * (p j - u j)) - a n * finiteKL u p ≤ cost n at hc
    rw [Finset.sum_range_succ,Finset.sum_range_succ cost,
      Nat.add_sub_cancel,iden]
    change _ + (∑ j, g n j * (p j - u j)) ≤ _
    linarith

theorem variable_entropy :
  ∀ {d : ℕ} [NeZero d] (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ),
    0 < T → (∀ i < T, 0 < a i) → Monotone a →
    ∀ u ∈ nonnegativeMassSimplex d 1,
      (∑ i ∈ range T, ∑ j, g i j * (egPredict a g i j - u j)) ≤
        a (T-1) * (entropy u + Real.log d) +
          ∑ i ∈ range T, ‖g i‖^2 / (2 * a i) := by
  intro d _ a g T hT ha hm
  apply entropy_transfer a g T (fun i => ‖g i‖^2 / (2 * a i)) hT ha hm
  intro i hi u hu
  have hp := eg_mass a g i
  exact entropy_cost u _ _ hu hp.2 hp.1.2 _ (ha i hi)
end

section
theorem scale_pos {α L : ℝ} (ha : 0 < α) (hL : 0 < L) (i : ℕ) :
    0 < egScale α L i := by unfold egScale; positivity

theorem scale_mono {α L : ℝ} (ha : 0 < α) (hL : 0 < L) :
    Monotone (egScale α L) := by
  intro i j hij
  unfold egScale
  gcongr

theorem prefix_cost {d : ℕ} (g : ℕ → Fin d → ℝ) (T : ℕ) (L : ℝ)
    (hg : ∀ i < T, ‖g i‖ ≤ L) :
    (∑ i ∈ range T, ‖g i‖^2 / Real.sqrt ((i:ℝ)+1)) ≤ L^2 * (2 * Real.sqrt T) := by
  have h := BanditRL.OnlineAdaptiveEnergy.sum_div_sqrt_prefix (fun _ => 1) T (by simp)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg L))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_div_assoc,mul_one]
  have hle := hg i (Finset.mem_range.mp hi)
  gcongr
end

section
theorem anytime_entropy :
  ∀ {d : ℕ} [NeZero d] (α L : ℝ) (g : ℕ → Fin d → ℝ)
    (ℓ : ℕ → (Fin d → ℝ) → ℝ) (T : ℕ),
    0 < α → 0 < L → (∀ i < T, ‖g i‖ ≤ L) →
    let x := egPredict (egScale α L) g
    (∀ i < T, ∀ u ∈ nonnegativeMassSimplex d 1,
      ℓ i (x i) - ℓ i u ≤ ∑ j, g i j * (x i j - u j)) →
    ∀ u ∈ nonnegativeMassSimplex d 1,
      let R := ∑ i ∈ range T, (ℓ i (x i) - ℓ i u)
      let A := α * (entropy u + Real.log d)
      R ≤ L * Real.sqrt T * A +
        1 / (2 * α * L) * ∑ i ∈ range T, ‖g i‖^2 / Real.sqrt ((i:ℝ)+1) ∧
      R ≤ L * Real.sqrt T * (A + 1/α) ∧
      R ≤ L * Real.sqrt T * (α * Real.log d + 1/α) := by
  intro d _ α L g ℓ T ha hL hg x h u hu R A
  have hv : R ≤ L * Real.sqrt T * A +
      1 / (2 * α * L) * ∑ i ∈ range T, ‖g i‖^2 / Real.sqrt ((i:ℝ)+1) := by
    by_cases he : T = 0
    · simp [R,he]
    have hl := variable_entropy _ g T (Nat.pos_of_ne_zero he)
      (fun i _ => scale_pos ha hL i) (scale_mono ha hL) u hu
    have hc : egScale α L (T-1) = α * L * Real.sqrt T := by
      unfold egScale
      rw [Nat.cast_sub (by omega : 1 ≤ T),Nat.cast_one,sub_add_cancel]
    apply le_trans (Finset.sum_le_sum (s := range T)
      (fun i hi => h i (mem_range.mp hi) u hu))
    refine hl.trans_eq ?_
    rw [hc,Finset.mul_sum]
    congr 1
    · unfold A
      ring
    · apply Finset.sum_congr rfl
      intro i _
      unfold egScale
      ring
  have hs : R ≤ L * Real.sqrt T * (A + 1/α) := by
    refine hv.trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_cost g T L hg)
      (by positivity : (0:ℝ) ≤ 1/(2*α*L)))).trans_eq ?_
    field_simp
  refine ⟨hv,hs,hs.trans ?_⟩
  have he := (entropy_range u hu).2
  have hh : A ≤ α * Real.log d := mul_le_mul_of_nonneg_left (by linarith) ha.le
  exact mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (by positivity)
end

end BanditRL.OnlineEntropy.KLBoundary
