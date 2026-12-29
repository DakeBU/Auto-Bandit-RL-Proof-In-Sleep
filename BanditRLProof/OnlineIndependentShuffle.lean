import BanditRLProof.OnlineEmpiricalLaw

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 3.11 (partial), printed p. 29, PDF p. 41.
A fixed or independently selected permutation of an i.i.d. sample preserves its unconditional product law. This includes a uniform shuffle.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineSampling

theorem iid_reordering {D : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {T : ℕ} (σ : Equiv.Perm (Fin T)) :
    MeasurePreserving (fun (S : Fin T → D) i => S (σ i))
      (Measure.pi (fun _ : Fin T => ρ)) (Measure.pi (fun _ : Fin T => ρ)) := by
  have he : (fun (S : Fin T → D) i => S (σ i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => D) σ.symm) := by
    funext S i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply σ.symm
      (β := fun _ => D) S (σ i)).symm
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => ρ) σ.symm

theorem independent_reordering {D K : Type*} [MeasurableSpace D] [MeasurableSpace K]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (ν : Measure K) [IsProbabilityMeasure ν]
    {T : ℕ} (σ : K → Equiv.Perm (Fin T)) (hs : ∀ i, Measurable (fun k => σ k i)) :
    let μ := Measure.pi (fun _ : Fin T => ρ)
    MeasurePreserving (fun (p : K × (Fin T → D)) i => p.2 (σ p.1 i)) (ν.prod μ) μ := by
  intro μ
  let g : K × (Fin T → D) → Fin T → D := fun p i => p.2 (σ p.1 i)
  have hev : Measurable (fun p : (Fin T → D) × Fin T => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_lambda g fun i =>
    hev.comp (measurable_snd.prodMk ((hs i).comp measurable_fst))
  refine ⟨hg, ?_⟩
  ext s h
  rw [Measure.map_apply hg h, Measure.prod_apply (hg h)]
  have hf : ∀ k, μ (Prod.mk k ⁻¹' (g ⁻¹' s)) = μ s :=
    fun k => (iid_reordering ρ (σ k)).measure_preimage h.nullMeasurableSet
  simp_rw [hf]
  simp

theorem uniform_reordering {D : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {T n : ℕ} [NeZero n] (e : Fin n ≃ Equiv.Perm (Fin T)) :
    let μ := Measure.pi (fun _ : Fin T => ρ)
    MeasurePreserving (fun (p : Fin n × (Fin T → D)) i => p.2 (e p.1 i))
      ((PMF.uniformOfFintype (Fin n)).toMeasure.prod μ) μ := by
  exact independent_reordering ρ _ e (fun _ => measurable_of_countable _)

end BanditRL.OnlineSampling
