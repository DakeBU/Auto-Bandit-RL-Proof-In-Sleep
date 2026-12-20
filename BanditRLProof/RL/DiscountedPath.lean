import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Infinite trajectories and one-step marginal recursion for a time-homogeneous Markov kernel. The coordinate projection uses the whole prefix law, including the time-zero draw.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open MeasureTheory ProbabilityTheory Preorder

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K]

def nextStep (n : ℕ) : Kernel ((i : Finset.Iic n) → X) X :=
  K.comap (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (n : ℕ) : IsMarkovKernel (nextStep K n) := by
  unfold nextStep
  infer_instance

def paths (μ : Measure X) : Measure (ℕ → X) :=
  Kernel.trajMeasure μ (nextStep K)

instance (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (paths K μ) := by
  unfold paths
  infer_instance

variable (μ : Measure X) [IsProbabilityMeasure μ]

def marginal (n : ℕ) : Measure X := (paths K μ).map (fun ω => ω n)

omit [IsProbabilityMeasure μ] in
theorem marginal_zero : marginal K μ 0 = μ := by
  let e : X ≃ᵐ ((i : Finset.Iic 0) → X) :=
    (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X)).symm
  have h : (paths K μ).map (frestrictLe 0) = μ.map e := by
    unfold paths Kernel.trajMeasure
    rw [Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
  have h' := congrArg (fun ν => Measure.map e.symm ν) h
  dsimp only at h'
  rw [Measure.map_map e.symm.measurable (measurable_frestrictLe _),
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h'
  exact h'

theorem marginal_succ (n : ℕ) : marginal K μ (n+1) = K ∘ₘ marginal K μ n := by
  let last : ((i : Finset.Iic n) → X) → X := fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hm : Measurable last := measurable_pi_apply _
  have h : (paths K μ).map (frestrictLe n) ⊗ₘ nextStep K n =
      (paths K μ).map (fun ω => (frestrictLe n ω, ω (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hs
  have hmarg : marginal K μ n = ((paths K μ).map (frestrictLe n)).map last := by
    rw [Measure.map_map hm (measurable_frestrictLe _)]
    rfl
  rw [hmarg, ← Measure.deterministic_comp_eq_map hm, Measure.comp_assoc,
      Kernel.comp_deterministic_eq_comap]
  exact hs.symm

theorem marginal_shift (n : ℕ) :
    marginal K μ (n+1) = marginal K (K ∘ₘ μ) n := by
  induction n with
  | zero => rw [marginal_succ, marginal_zero, marginal_zero]
  | succ n ih => rw [marginal_succ K μ, ih, marginal_succ]

omit [IsProbabilityMeasure μ] in
theorem integral_after_kernel {Y : Type*} [MeasurableSpace Y] (L : Kernel X Y)
    [IsMarkovKernel L] {f : Y → ℝ} (hi : Integrable f (L ∘ₘ μ)) :
    ∫ y, f y ∂(L ∘ₘ μ) = ∫ x, (∫ y, f y ∂L x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply]

omit [IsProbabilityMeasure μ] in
/-- Average over the starting point, without conditioning on a null event. -/
theorem paths_average {f : (ℕ → X) → ℝ} (hi : Integrable f (paths K μ)) :
    ∫ ω, f ω ∂(paths K μ) = ∫ x, (∫ ω, f ω ∂(paths K (Measure.dirac x))) ∂μ := by
  let e : X ≃ᵐ ((i : Finset.Iic 0) → X) :=
    (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X)).symm
  let L : Kernel X (ℕ → X) := (Kernel.traj (X := fun _ => X) (nextStep K) 0).comap (⇑e) e.measurable
  have hp (ν : Measure X) : paths K ν = L ∘ₘ ν := by
    unfold paths Kernel.trajMeasure
    rw [← Measure.deterministic_comp_eq_map e.measurable, Measure.comp_assoc,
        Kernel.comp_deterministic_eq_comap]
  rw [hp] at hi ⊢
  rw [integral_after_kernel μ L hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [hp]
  exact congrArg (fun ν => ∫ ω, f ω ∂ν) (Measure.dirac_bind L.measurable x).symm

end BanditRLProof.DiscountedRL
