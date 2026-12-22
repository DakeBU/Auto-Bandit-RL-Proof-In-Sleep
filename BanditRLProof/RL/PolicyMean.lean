import BanditRLProof.RL.DatedReturn
import BanditRLProof.RL.DiagonalLaw

/-!
Agarwal et al., June 27, 2026. Lemma 8.16, p. 105. Integrate the recursion for the actual
return using the pair law and the law of the following state.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem return_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)) (h : ℕ) :
    Measurable (returnAt M H π hp h) := by
  have aux (N : Model S A) (ρ : Rule S A) (k : ℕ) (p : Past S A) :
      Measurable (runV N ρ k p) :=
    (policy_bounds N ρ k).2.1.comp (measurable_prodMk_left (x := p))
  exact aux (reverseData M H) (dated H π hp) (H-h) (fun _ => Sum.inl ())

theorem next_mean {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)) (h : ℕ) (v : S → ℝ)
    (hi : Integrable v (stateLaw M μ π (h+1))) :
    (∫ y, v y ∂stateLaw M μ π (h+1)) =
      ∫ x, ∫ y, v y ∂M.P h x ∂pairLaw M μ π h := by
  haveI := (occupancy_laws M μ π hp h).2.1
  rw [← (diagonal_law M μ π hp h).2.1] at hi ⊢
  rw [integral_map measurable_snd.aemeasurable hi.1]
  exact Measure.integral_compProd (μ := pairLaw M μ π h) (κ := M.P h)
    (f := fun z => v z.2) (hi.comp_measurable measurable_snd)

theorem policy_mean :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H : ℕ)
    (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)), ∀ h < H,
    (∫ x, returnAt M H π hp h x ∂stateLaw M μ π h) =
      (∫ z, M.r h z ∂pairLaw M μ π h) +
        ∫ y, returnAt M H π hp (h+1) y ∂stateLaw M μ π (h+1) := by
  intro S A _ _ M μ _ H π hp h hh
  haveI := (occupancy_laws M μ π hp h).2.1
  haveI := (occupancy_laws M μ π hp (h+1)).1
  let p : Past S A := fun _ => Sum.inl ()
  let v := returnAt M H π hp (h+1)
  have hi : Integrable v (stateLaw M μ π (h+1)) :=
    runV_int (reverseData M H) (dated H π hp) (H-(h+1)) p (stateLaw M μ π (h+1))
  let u := fun x => ∫ y, v y ∂M.P h x
  have hm : Measurable u :=
    ((return_measurable M H π hp (h+1)).stronglyMeasurable.integral_kernel).measurable
  have hb (x : S × A) : u x ∈ Set.Icc 0 ((H-(h+1) : ℕ) : ℝ) :=
    (finite_mean (g := v) (return_measurable M H π hp (h+1))
      ((policy_bounds (reverseData M H) (dated H π hp) (H-(h+1))).2.2 p) (M.P h x)).2
  have hu := (finite_mean hm hb (pairLaw M μ π h)).1
  have hr := (finite_mean (M.meas h) (M.bounds h) (pairLaw M μ π h)).1
  rw [next_mean M μ π hp h v hi,← integral_add hr hu]
  exact (congrArg (fun f : S → ℝ => ∫ s, f s ∂stateLaw M μ π h)
    (funext ((dated_return M H π hp).2.2 h hh))).trans
    (integral_map (φ := fun s => (s,π h s)) (measurable_id.prodMk (hp h)).aemeasurable
      (hr.add hu).1).symm

end BanditRLProof.RL.BellmanRank
