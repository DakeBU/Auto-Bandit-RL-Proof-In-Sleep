import BanditRLProof.RL.RollInLaw
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
Generate a path with the dated policy and recover the roll-in
distribution at every date.
-/

open MeasureTheory ProbabilityTheory Preorder BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Dated transition from the last state in a prefix and the prescribed action. -/
def rolloutStep {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (π : ℕ → S → A) (hp : ∀ h, Measurable (π h)) (h : ℕ) :
    Kernel ((i : Finset.Iic h) → S) S :=
  let j : Finset.Iic h := ⟨h,Finset.mem_Iic.mpr le_rfl⟩
  (M.P h).comap (fun w => (w j,π h (w j)))
    ((measurable_pi_apply j).prodMk ((hp h).comp (measurable_pi_apply j)))

/-- Path law from the initial distribution and the sequence of policy-dependent transitions. -/
def rolloutLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (π : ℕ → S → A) (hp : ∀ h, Measurable (π h)) :
    Measure (ℕ → S) :=
  letI : ∀ h, IsMarkovKernel (rolloutStep M π hp h) :=
    fun h => by unfold rolloutStep; dsimp only; infer_instance
  Kernel.trajMeasure μ (rolloutStep M π hp)

theorem dated_state_law :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → S → A) (hp : ∀ h, Measurable (π h)),
    IsProbabilityMeasure (rolloutLaw M μ π hp) ∧
    ∀ h, (rolloutLaw M μ π hp).map (fun w => w h) = stateLaw M μ π h := by
  intro S A _ _ M μ _ π hp
  letI : ∀ h, IsMarkovKernel (rolloutStep M π hp h) :=
    fun h => by unfold rolloutStep; dsimp only; infer_instance
  let ν := rolloutLaw M μ π hp
  haveI : IsProbabilityMeasure ν := by unfold ν rolloutLaw; infer_instance
  refine ⟨this,?_⟩
  intro h
  induction h with
  | zero =>
    let e : S ≃ᵐ ((i : Finset.Iic 0) → S) :=
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => S)).symm
    have h0 : ν.map (frestrictLe 0) = μ.map e := by
      unfold ν rolloutLaw Kernel.trajMeasure
      rw [Measure.map_comp _ _ (measurable_frestrictLe _),Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self,Measure.id_comp]
    have hx := congrArg (fun ρ => Measure.map e.symm ρ) h0
    dsimp only at hx
    rw [Measure.map_map e.symm.measurable (measurable_frestrictLe _),
      Measure.map_map e.symm.measurable e.measurable,e.symm_comp_self,Measure.map_id] at hx
    exact hx
  | succ h ih =>
    let last : ((i : Finset.Iic h) → S) → S := fun w => w ⟨h,Finset.mem_Iic.mpr le_rfl⟩
    let act : S → S × A := fun s => (s,π h s)
    have hl : Measurable last := measurable_pi_apply _
    have ha : Measurable act := measurable_id.prodMk (hp h)
    have he : ν.map (frestrictLe h) ⊗ₘ rolloutStep M π hp h =
        ν.map (fun w => (frestrictLe h w,w (h+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hs := congrArg Measure.snd he
    rw [Measure.snd_compProd,Measure.snd,Measure.map_map measurable_snd (by fun_prop)] at hs
    have hm : stateLaw M μ π h = (ν.map (frestrictLe h)).map last := by
      rw [Measure.map_map hl (measurable_frestrictLe _),← ih]
      rfl
    rw [stateLaw,hm,Measure.map_map ha hl,← Measure.deterministic_comp_eq_map (ha.comp hl),
      Measure.comp_assoc,Kernel.comp_deterministic_eq_comap]
    exact hs.symm

end BanditRLProof.RL.BellmanRank
