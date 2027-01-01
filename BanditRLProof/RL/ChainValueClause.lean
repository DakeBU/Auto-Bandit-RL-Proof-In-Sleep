import BanditRLProof.RL.ChainBenchmark

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Construct matching four-action policies and specialize the suboptimality bound to the printed direct-coordinate conditions and caption payoff.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_direct_exists (H : ℕ) (z : Fin (H+2) → Fin 3 → ℝ)
    (hz : ∀ s i, z s i ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ s, ∑ i, z s i ≤ 1) :
    ∃ π : Kernel (Fin (H+2)) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = z s i := by
  exact (direct_kernel_criterion z).mpr fun s =>
    ⟨fun i => (hz s i).1.le, hs s⟩

theorem chain_direct_gap (H : ℕ) (h : 1 ≤ H) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1) (hone : q 0 = 1)
    (z : Fin (H+2) → Fin 3 → ℝ) (hf : ∀ s, z s 0 < 1/4)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π]
    (hm : ∀ s (i : Fin 3), (π s).real {i.castSucc} = z s i) :
    ((H:ℝ)+1)/8 - ((H:ℝ)+1)^2 / 3^H ≤
      topV P (chainPayoff H q) (chainDiscount H) (chainIndex H 0) - stateValue P π (chainPayoff H q) (chainDiscount H) (chainIndex H 0) := by
  apply chain_stationary_gap H h P hP q hq hone π
  intro j _
  exact (hm (chainIndex H (j+1)) 0).trans_le (hf _).le

theorem chain_value_clause (H : ℕ) (h : 1 ≤ H) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (z : Fin (H+2) → Fin 3 → ℝ)
    (hz : ∀ s i, z s i ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ s, ∑ i, z s i ≤ 1) (hf : ∀ s, z s 0 < 1/4) :
    (∃ π : Kernel (Fin (H+2)) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = z s i) ∧
    (∀ (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π],
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = z s i) →
      ((H:ℝ)+1)/8 - ((H:ℝ)+1)^2 / 3^H ≤
        topV P (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0) -
        stateValue P π (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0)) := by
  refine ⟨chain_direct_exists H z hz hs, ?_⟩
  intro π hπ hm
  exact chain_direct_gap H h P hP (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)
    (fun a => by by_cases ha : a = 0 <;> simp [ha]) rfl z hf π hm

end BanditRLProof.PolicyGradient
