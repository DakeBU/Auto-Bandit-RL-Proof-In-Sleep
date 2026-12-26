import BanditRLProof.RL.DatedStateLaw
import BanditRLProof.RL.PrefixTransition
import BanditRLProof.RL.ErrorObservations

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
The law of any recorded triple in a finite episode agrees with the Q
observation law.
-/

open MeasureTheory ProbabilityTheory Preorder BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Distribution of the H state, action and successor triples read from one common path. -/
def episodeLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (H : ℕ) (π : ℕ → S → A)
    (hp : ∀ h, Measurable (π h)) : Measure (Fin H → (S × A) × S) :=
  (rolloutLaw M μ π hp).map
    (fun w (h : Fin H) => ((w h,π h (w h)),w (h.val+1)))

theorem episode_projection :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H : ℕ)
    (π : ℕ → S → A) (hp : ∀ h, Measurable (π h)),
    IsProbabilityMeasure (episodeLaw M μ H π hp) ∧
    ∀ h : Fin H, (episodeLaw M μ H π hp).map (fun z => z h) = observationLaw M μ h π π := by
  intro S A _ _ M μ _ H π hp
  let ν := rolloutLaw M μ π hp
  obtain ⟨hν,hh⟩ := dated_state_law M μ π hp
  letI : ∀ n, IsMarkovKernel (rolloutStep M π hp n) :=
    fun n => by unfold rolloutStep; dsimp only; infer_instance
  let F := fun (w : ℕ → S) (h : Fin H) => ((w h,π h (w h)),w (h.val+1))
  have hf : Measurable F := measurable_pi_lambda _ fun h =>
    ((measurable_pi_apply h.val).prodMk ((hp h).comp (measurable_pi_apply h.val))).prodMk
      (measurable_pi_apply (h.val+1))
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable,?_⟩
  intro h
  let n := h.val
  let last : ((i : Finset.Iic n) → S) → S := fun w => w ⟨n,Finset.mem_Iic.mpr le_rfl⟩
  let act : S → S × A := fun s => (s,π n s)
  have hl : Measurable last := measurable_pi_apply _
  have ha : Measurable act := measurable_id.prodMk (hp n)
  have hj : ν.map (frestrictLe n) ⊗ₘ rolloutStep M π hp n =
      ν.map (fun w => (frestrictLe n w,w (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  haveI : IsProbabilityMeasure (ν.map (frestrictLe n)) :=
    Measure.isProbabilityMeasure_map (measurable_frestrictLe n).aemeasurable
  have ht := prefix_transition (ν.map (frestrictLe n)) (M.P n) (act ∘ last) (ha.comp hl)
  have hm : (ν.map (frestrictLe n)).map (act ∘ last) =
      (stateLaw M μ π n).map act := by
    rw [← Measure.map_map ha hl,Measure.map_map hl (measurable_frestrictLe n),← hh]
    rfl
  let read := fun p : ((i : Finset.Iic n) → S) × S => ((act ∘ last) p.1,p.2)
  have hr : Measurable read := ((ha.comp hl).comp measurable_fst).prodMk measurable_snd
  change (ν.map (frestrictLe n) ⊗ₘ rolloutStep M π hp n).map read = _ at ht
  rw [hm,hj,Measure.map_map hr (by fun_prop)] at ht
  unfold episodeLaw
  rw [Measure.map_map (measurable_pi_apply h) hf]
  exact ht

end BanditRLProof.RL.BellmanRank
