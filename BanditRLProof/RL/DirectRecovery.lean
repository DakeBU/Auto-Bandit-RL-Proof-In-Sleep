import BanditRLProof.RL.DirectKernel

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Test whether a table is realizable, recover every four-action Markov kernel on a countable state space with measurable singletons, and prove uniqueness of its coordinates.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem direct_kernel_criterion {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (z : S → Fin 3 → ℝ) :
    (∃ π : Kernel S (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = z s i) ↔
      ∀ s, (∀ i, 0 ≤ z s i) ∧ ∑ i, z s i ≤ 1 := by
  constructor
  · rintro ⟨π,hπ,hm⟩ s
    letI := hπ
    let p := fun a : Fin 4 => (π s).real {a}
    have hp : p ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun _ => measureReal_nonneg, by simp [p]⟩
    rw [← direct_valid, ← direct_unique (z s) p hp (hm s)]
    exact hp
  · intro h
    have hv := fun s => (direct_valid (z s)).mpr (h s)
    refine ⟨directKernel z hv, direct_kernel_markov z hv, ?_⟩
    intro s i
    rw [direct_kernel_mass,direct_free]

theorem direct_kernel_recover {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (π : Kernel S (Fin 4)) [IsMarkovKernel π] :
    ∃ (z : S → Fin 3 → ℝ) (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4)),
      directKernel z hz = π := by
  let p := fun (s : S) (a : Fin 4) => (π s).real {a}
  let z := fun (s : S) (i : Fin 3) => p s i.castSucc
  have hp (s : S) : p s ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun _ => measureReal_nonneg, by simp [p]⟩
  have he (s : S) : directRow (z s) = p s := direct_recover _ (hp s)
  have hv (s : S) : directRow (z s) ∈ stdSimplex ℝ (Fin 4) := by rw [he]; exact hp s
  refine ⟨z,hv,?_⟩
  letI := direct_kernel_markov z hv
  have heq (s : S) : directKernel z hv s = π s := by
    apply ext_iff_measureReal_singleton.mpr
    intro a
    rw [direct_kernel_mass,he]
  ext s t _
  rw [heq]

theorem direct_kernel_injective {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (z : S → Fin 3 → ℝ) (w : S → Fin 3 → ℝ)
    (hz : ∀ s, directRow (z s) ∈ stdSimplex ℝ (Fin 4))
    (hw : ∀ s, directRow (w s) ∈ stdSimplex ℝ (Fin 4))
    (he : directKernel z hz = directKernel w hw) :
    z = w := by
  funext s
  apply direct_injective
  funext a
  rw [← direct_kernel_mass z hz, ← direct_kernel_mass w hw, he]

end BanditRLProof.PolicyGradient
