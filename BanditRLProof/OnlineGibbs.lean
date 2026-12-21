import BanditRLProof.OnlineEntropyEdge
import BanditRLProof.Algorithms.StochasticGradientBanditAudit
/-!
Orabona v10, Section 6.6, printed pp. 78-80.
The bandit softmax law is the unique maximizer on the closed simplex.
Its exact KL gap also identifies the entropic mirror update.
-/

open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

section
theorem softmax_mass {d : ℕ} [NeZero d] (θ : Fin d → ℝ) :
    softmaxProbability θ ∈ nonnegativeMassSimplex d 1 :=
  ⟨softmaxProbability_nonneg θ,softmaxProbability_sum θ⟩

theorem log_probability {d : ℕ} [NeZero d] (θ : Fin d → ℝ) (i : Fin d) :
    Real.log (softmaxProbability θ i) = θ i - Real.log (softmaxDenominator θ) := by
  rw [softmaxProbability,Real.log_div (Real.exp_pos _).ne' (softmaxDenominator_pos θ).ne',
    Real.log_exp]

theorem log_gap {d : ℕ} [NeZero d] (θ x : Fin d → ℝ) (hx : x ∈ nonnegativeMassSimplex d 1) :
    Real.log (softmaxDenominator θ) - ((∑ i, θ i * x i) - entropy x) =
      finiteKL x (softmaxProbability θ) := by
  have h (i : Fin d) :
      x i * Real.log (x i / softmaxProbability θ i) =
        x i * Real.log (x i) - θ i * x i + Real.log (softmaxDenominator θ) * x i := by
    by_cases hi : x i = 0
    · simp [hi]
    rw [Real.log_div hi (softmaxProbability_pos θ i).ne',log_probability]
    ring
  simp only [finiteKL,h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    hx.2,entropy]
  ring

theorem gibbs_maximum :
  ∀ {d : ℕ} [NeZero d] (θ : Fin d → ℝ),
    let V := nonnegativeMassSimplex d 1
    let F := fun x => (∑ i, θ i * x i) - entropy x
    IsGreatest (F '' V) (Real.log (softmaxDenominator θ)) ∧
      {x | x ∈ V ∧ IsMaxOn F V x} = {softmaxProbability θ} ∧
      ∀ x ∈ V, Real.log (softmaxDenominator θ) - F x = finiteKL x (softmaxProbability θ) := by
  intro d _ θ V F
  let p := softmaxProbability θ
  let A := Real.log (softmaxDenominator θ)
  have hp : p ∈ V := softmax_mass θ
  have h (x : Fin d → ℝ) (hx : x ∈ V) : F x ≤ A ∧ (F x = A ↔ x = p) := by
    have he : A - F x = finiteKL x p := log_gap θ x hx
    have hk := closed_comparator x p hx (softmaxProbability_pos θ) hp.2
    refine ⟨by linarith [hk.1,sq_nonneg (∑ i, |x i-p i|)],?_⟩
    rw [← hk.2,← he,sub_eq_zero,eq_comm]
  have he := (h p hp).2.mpr rfl
  refine ⟨⟨⟨p,hp,he⟩,?_⟩,?_,fun x hx => log_gap θ x hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).1
  · ext x
    rw [Set.mem_setOf_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx,hm⟩
      have hh : F p ≤ F x := hm hp
      exact (h x hx).2.mp (le_antisymm (h x hx).1 (he ▸ hh))
    · rintro rfl
      refine ⟨hp,?_⟩
      rw [isMaxOn_iff]
      intro y hy
      exact (h y hy).1.trans_eq he.symm
end

section
theorem log_derivative :
  ∀ {d : ℕ} [NeZero d] (θ : Fin d → ℝ),
    let L := fun z : Fin d → ℝ => Real.log (softmaxDenominator z)
    DifferentiableAt ℝ L θ ∧
      ∀ v : Fin d → ℝ, fderiv ℝ L θ v = ∑ i, softmaxProbability θ i * v i := by
  intro d _ θ L
  let P (i : Fin d) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
  have hi (i : Fin d) : HasFDerivAt (fun a : Fin d → ℝ => Real.exp (a i))
      (Real.exp (θ i) • P i) θ :=
    HasDerivAt.comp_hasFDerivAt (f := fun a : Fin d → ℝ => a i) θ
      (Real.hasDerivAt_exp _) (hasFDerivAt_apply i θ)
  have hs : HasFDerivAt softmaxDenominator (∑ i, Real.exp (θ i) • P i) θ :=
    HasFDerivAt.fun_sum (fun i _ => hi i)
  have h : HasFDerivAt L ((softmaxDenominator θ)⁻¹ • ∑ i, Real.exp (θ i) • P i) θ :=
    HasDerivAt.comp_hasFDerivAt θ (Real.hasDerivAt_log (softmaxDenominator_pos θ).ne') hs
  refine ⟨h.differentiableAt,fun v => ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    Finset.mul_sum,softmaxProbability]
  apply Finset.sum_congr rfl
  intro i _
  change (softmaxDenominator θ)⁻¹ * (Real.exp (θ i) * v i) = _
  ring

theorem softmax_odds :
  ∀ {d : ℕ} [NeZero d] (θ : Fin d → ℝ) (j k : Fin d),
    softmaxProbability θ j / softmaxProbability θ k = Real.exp (θ j - θ k) := by
  intro d _ θ j k
  rw [softmaxProbability,softmaxProbability,Real.exp_sub]
  exact div_div_div_cancel_right₀ (softmaxDenominator_pos θ).ne' _ _
end

section
theorem mirror_entropy {d : ℕ} (x g z : Fin d → ℝ) (η : ℝ) (hx : ∀ i, 0 < x i)
    (sx : (∑ i, x i) = 1) (hz : z ∈ nonnegativeMassSimplex d 1) :
    η * (∑ i, g i * z i) + divergence z x =
      1 - ((∑ i, (Real.log (x i) + 1 - η * g i) * z i) - entropy z) := by
  rw [simplex_identity _ _ hz.1 hx hz.2 sx,finiteKL,entropy,Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (z i - ((Real.log (x i) + 1 - η * g i) * z i - z i * Real.log (z i))) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : z i = 0
      · simp [hi]
      rw [Real.log_div hi (hx i).ne']
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hz.2]

theorem normalized_weight {d : ℕ} (x g : Fin d → ℝ) (η : ℝ)
    (hx : ∀ i, 0 < x i) (j : Fin d) :
    softmaxProbability (fun i => Real.log (x i) + 1 - η * g i) j =
      x j * Real.exp (-η * g j) / ∑ i, x i * Real.exp (-η * g i) := by
  have h (i : Fin d) : Real.exp (Real.log (x i) + 1 - η * g i) =
      Real.exp 1 * (x i * Real.exp (-η * g i)) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (hx i),neg_mul]
    ring
  simp only [softmaxProbability,softmaxDenominator,h,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos 1).ne'

theorem entropy_update :
  ∀ {d : ℕ} [NeZero d] (x g : Fin d → ℝ) (η : ℝ),
    (∀ i, 0 < x i) → (∑ i, x i) = 1 → 0 < η →
    let V := nonnegativeMassSimplex d 1
    let θ := fun i => Real.log (x i) + 1 - η * g i
    let F := fun z => η * (∑ i, g i * z i) + divergence z x
    {z | z ∈ V ∧ IsMinOn F V z} = {softmaxProbability θ} ∧
      ∀ j, softmaxProbability θ j =
        x j * Real.exp (-η * g j) / ∑ i, x i * Real.exp (-η * g i) := by
  intro d _ x g η hx sx _ V θ F
  refine ⟨?_,normalized_weight x g η hx⟩
  rw [← (gibbs_maximum θ).2.1]
  ext z
  simp only [Set.mem_setOf_eq,isMinOn_iff,isMaxOn_iff]
  apply and_congr_right
  intro hz
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  dsimp only [F,θ]
  rw [mirror_entropy x g z η hx sx hz,mirror_entropy x g u η hx sx hu,sub_le_sub_iff_left]
end

end BanditRL.OnlineEntropy.KLBoundary
