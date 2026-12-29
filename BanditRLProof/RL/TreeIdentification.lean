import BanditRLProof.RL.TreeOptimalValue
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 204–205, Step 1. Quantitative identification from a randomized Markov policy.
The general performance inequality applies to every finite discrete model at a given state and date.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.FiniteHorizonRL
noncomputable section
namespace BanditRLProof.LinearTree

/-- One point of largest singleton mass. Only used on inputs where a strict majority guarantees uniqueness. -/
def mostLikely {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (μ : Measure A) : A :=
  Classical.choose (Finite.exists_max (fun a => μ.real {a}))

theorem action_loss :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype S] [Fintype A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    (M : MDP S A) (π : MarkovPolicy M) (h : ℕ) (hh : h < M.horizon)
    (s : S) (k : A) (g : ℝ),
    (∀ a, a ≠ k → M.bellmanQ (M.optimalValueAt (h+1) hh) s a ≤
      M.optimalValueAt h hh.le s - g) →
    g * (1 - (π.actionKernel ⟨h,hh⟩ s).real {k}) ≤
      M.optimalValueAt h hh.le s - π.valueAt h hh.le s := by
  intro S A _ _ _ _ _ _ _ M π h hh s k g hg
  let μ := π.actionKernel ⟨h,hh⟩ s
  let V := M.optimalValueAt h hh.le s
  let f := M.bellmanQ (M.optimalValueAt (h+1) hh) s
  let u := ({k} : Set A).indicator (fun _ => g)
  have hm : MeasurableSet ({k} : Set A) := measurableSet_singleton _
  have hi : Integrable u μ := (integrable_const g).indicator hm
  have hq : ∀ a, f a ≤ (V - g) + u a := by
    intro a
    by_cases ha : a = k
    · have hu : u a = g := Set.indicator_of_mem (by simpa using ha : a ∈ ({k} : Set A)) _
      rw [hu,sub_add_cancel]
      dsimp only [V]
      rw [M.optimalValueAt_bellman h hh]
      exact M.bellmanQ_le_optimalBellman _ _ _
    · have hu : u a = 0 := Set.indicator_of_notMem (show a ∉ ({k} : Set A) from ha) _
      rw [hu,add_zero]
      exact hg a ha
  have hπ : π.valueAt h hh.le s ≤ ∫ a, f a ∂μ := by
    rw [π.valueAt_bellman h hh]
    exact π.bellman_mono ⟨h,hh⟩ (π.valueAt_le_optimalValueAt (h+1) hh) s
  have he := hπ.trans (integral_mono (integrable_of_fintype _ _ (measurable_of_finite f))
    ((integrable_const (V-g)).add hi) hq)
  have hu : (∫ a, u a ∂μ) = μ.real {k} * g := integral_indicator_const g hm
  change π.valueAt h hh.le s ≤ ∫ a, (V-g) + u a ∂μ at he
  rw [integral_add (integrable_const (V-g)) hi,hu,integral_const,probReal_univ,one_smul] at he
  change g * (1 - μ.real {k}) ≤ V - _
  linarith only [he]

theorem majority_unique {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] (k : A)
    (hk : 1/2 < μ.real {k}) : mostLikely μ = k := by
  have h : μ.real {k} ≤ μ.real {mostLikely μ} :=
    Classical.choose_spec (Finite.exists_max (fun a => μ.real {a})) k
  by_contra he
  have hd : Disjoint ({mostLikely μ} : Set A) {k} := Set.disjoint_singleton.mpr he
  have hb := measureReal_mono (μ := μ) (Set.subset_univ (({mostLikely μ} : Set A) ∪ {k}))
  rw [measureReal_union hd (measurableSet_singleton _),probReal_univ] at hb
  linarith

theorem identify_root :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)] [Nonempty A]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (k : A) (H : ℕ) (hh : 0 < H),
      let M := adjustedMDP ρ v k H
      let s : PathState A := some ⟨[],List.nodup_nil⟩
      ∀ π : MarkovPolicy M,
        π.valueAt 0 hh.le s ≥ M.optimalValueAt 0 hh.le s - 1/20 →
        let μ := π.actionKernel ⟨0,hh⟩ s
        47/50 ≤ μ.real {k} ∧ mostLikely μ = k := by
  intro A _ _ _ _ _ _ _ d ρ v hv k H hh M s π hπ μ
  have hb : ∀ a, a ≠ k → M.bellmanQ (M.optimalValueAt 1 hh) s a ≤
      M.optimalValueAt 0 hh.le s - 5/6 := by
    intro a ha
    obtain ⟨he,_,hc⟩ := root_scores ρ v hv k H hh
    rw [show M.optimalValueAt 0 hh.le s = 1 from he]
    exact (abs_le.mp (hc a ha)).2.trans (by linarith only [hv.2.1])
  have hp := action_loss M π 0 hh s k (5/6) hb
  have h : 47/50 ≤ μ.real {k} := by
    dsimp only [μ]
    linarith only [hp,hπ]
  exact ⟨h,majority_unique μ k (by linarith only [h])⟩

end BanditRLProof.LinearTree
