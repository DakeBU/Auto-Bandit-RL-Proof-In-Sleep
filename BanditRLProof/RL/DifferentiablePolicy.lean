import BanditRLProof.RL.TabularSoftmax

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111-113.
Examples 9.1 through 9.3. Tabular logits, dot products and differentiable scalar outputs all give differentiable probability tables for finite states and actions.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem smooth_entry {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype A] [Nonempty A] (z : E → A → ℝ)
    (hz : ∀ b, Differentiable ℝ (fun θ => z θ b)) (a : A) :
    Differentiable ℝ (fun θ => softmaxProbability (z θ) a) := by
  have hd : Differentiable ℝ (fun θ => softmaxDenominator (z θ)) :=
    Differentiable.fun_sum (A := fun b θ => Real.exp (z θ b)) (fun b _ => (hz b).exp)
  simp only [softmaxProbability, div_eq_mul_inv]
  exact (hz a).exp.mul (hd.inv (fun θ => (softmaxDenominator_pos (z θ)).ne'))

theorem tabular_policy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] :
    Differentiable ℝ (fun θ : S → A → ℝ => fun s a => softmaxProbability (θ s) a) := by
  refine differentiable_pi.mpr fun s => differentiable_pi.mpr fun a =>
    smooth_entry (fun θ : S → A → ℝ => θ s) (fun b => ?_) a
  have hs : Differentiable ℝ (fun θ : S → A → ℝ => θ s) := differentiable_apply s
  exact (differentiable_pi.mp hs b)

theorem log_linear_policy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {d : ℕ} (φ : S → A → Fin d → ℝ) :
    let p := fun (θ : Fin d → ℝ) s => softmaxProbability (fun b => ∑ j, θ j * φ s b j)
    Differentiable ℝ p ∧ ∀ θ s a,
      p θ s a = Real.exp (∑ j, θ j * φ s a j) /
        (∑ b, Real.exp (∑ j, θ j * φ s b j)) := by
  intro p
  refine ⟨differentiable_pi.mpr fun s => differentiable_pi.mpr fun a =>
    smooth_entry (fun (θ : Fin d → ℝ) b => ∑ j, θ j * φ s b j) (fun b => ?_) a,
    fun _ _ _ => rfl⟩
  exact Differentiable.fun_sum (A := fun j (θ : Fin d → ℝ) => θ j * φ s b j)
    (fun j _ => (differentiable_apply j).mul_const _)

theorem neural_policy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {d : ℕ} (f : (Fin d → ℝ) → S → A → ℝ)
    (hf : ∀ s a, Differentiable ℝ (fun θ => f θ s a)) :
    let p := fun θ s => softmaxProbability (f θ s)
    Differentiable ℝ p ∧ ∀ θ s a,
      p θ s a = Real.exp (f θ s a) / (∑ b, Real.exp (f θ s b)) := by
  intro p
  exact ⟨differentiable_pi.mpr fun s => differentiable_pi.mpr fun a =>
    smooth_entry (fun θ => f θ s) (hf s) a, fun _ _ _ => rfl⟩

end BanditRLProof.PolicyGradient
