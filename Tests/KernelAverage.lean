import BanditRLProof.RL.KernelAverage
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelAverageCanary

open BanditRLProof.RL.AngularLower

theorem take_last (κ : Kernel (ℕ → ℝ) ℝ) [IsMarkovKernel κ] :
    Measurable (fun s => ∫ x, (s 0 + x) ∂κ s) :=
  history_kernel_measurable κ (fun s x => s 0 + x)
    (((measurable_pi_apply 0).comp measurable_fst).add measurable_snd)

theorem bounded_ones (κ : Kernel (ℕ → ℝ) ℝ) [IsMarkovKernel κ] (s : ℕ → ℝ) :
    |∫ _, (-1:ℝ) ∂κ s| ≤ 1 :=
  bounded_kernel_norm κ (fun _ _ => -1) 1 (by intros; norm_num) s

theorem sampler_dirac {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D) (s : ℕ → ↥D) (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G)) :
    (∫ _ : I, G s x₀ ∂volume) = ∫ x, G s x ∂Measure.dirac x₀ := by
  exact sampler_integral (fun _ => Kernel.const _ (Measure.dirac x₀)) (fun _ _ _ => x₀)
    (fun _ => measurable_const) (by intros; simp) [] s G hg

end Tests.KernelAverageCanary
