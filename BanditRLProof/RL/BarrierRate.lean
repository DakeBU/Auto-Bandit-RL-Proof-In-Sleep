import BanditRLProof.RL.BarrierPrefix

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 123–124.
Use the exact sufficient budget to obtain a nonempty prefix. Prove the claimed minimum under the smoothness and coefficient hypotheses, including the zero initialization under full support.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def barrierBudget (γ ε M n m : ℝ) : ℝ :=
  320 * n^2 * m^2 / ((1-γ)^6 * ε^2) * M^2

theorem barrier_budget_nonempty (γ ε M n m : ℝ) (hlt : γ < 1)
    (he : 0 < ε) (hM : 1 ≤ M) (hn : 0 < n) (hm : 0 < m)
    (T : ℕ) (hc : barrierBudget γ ε M n m ≤ (T : ℝ)) :
    0 < T := by
  have hd := sub_pos.mpr hlt
  have hp := zero_lt_one.trans_le hM
  have hi : 0 < barrierBudget γ ε M n m := by unfold barrierBudget; positivity
  exact_mod_cast hi.trans_le hc

theorem corollary_10_5 {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (σ : Kernel S A) [IsMarkovKernel σ]
    (hopt : stateValue P σ r γ = topV P r γ)
    (hc : ∀ u, μ.real {u} = 0 → visits (planMass P γ ρ σ) u = 0)
    (θ : S → A → ℝ) (hu : ∀ s a, softmaxProbability (θ s) a = 1 / (Fintype.card A : ℝ))
    (ε β : ℝ) (he : 0 < ε) (hb : 0 < β) (T : ℕ) :
    let M := stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ))
    let κ := barrierWeight γ ε M
    let J := barrierObjective (logitReturn P μ γ r) κ
    let z := gradientTrajectory J (1 / β) θ
    gradientSmooth (tableObjective J) β →
    β ≤ 8 * γ / (1-γ)^3 + 2 * κ / (Fintype.card S : ℝ) →
    barrierBudget γ ε M (Fintype.card S : ℝ) (Fintype.card A : ℝ) ≤ (T : ℝ) →
    ∃ ht : 0 < T, (range T).inf' (nonempty_range_iff.mpr ht.ne')
      (fun t => primalCost ρ (topV P r γ) - logitReturn P ρ γ r (z t)) ≤ ε := by
  intro M κ J z hs huβ hn
  have hM : 1 ≤ M := occupancy_mismatch_unit P μ γ hγ hlt ρ σ hc
  have hT := barrier_budget_nonempty γ ε M _ _ hlt he hM (by positivity) (by positivity) T hn
  refine ⟨hT, ?_⟩
  by_cases hsmall : ε ≤ 1 / (1-γ)
  · have hk : 0 < κ := (tuned_barrier_identity γ ε M hlt he hM).1
    have hnS : 1 ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    have hcost := barrier_iteration_budget γ ε M _ _ β hγ hlt he hsmall hM hnS
      (show (0:ℝ) < Fintype.card A by positivity) huβ
    obtain ⟨t,ht,hg⟩ := barrier_prefix_witness P μ γ hγ hlt r hr θ hu κ β hk hb T hT hs
      (hcost.trans hn)
    exact (Finset.inf'_le _ (mem_range.mpr ht)).trans
      (tuned_stationary_value P μ γ hγ hlt r hr ρ σ hopt hc ε he (z t) hg)
  exact (Finset.inf'_le _ (mem_range.mpr hT)).trans
    (large_tolerance_gap P ρ γ hγ hlt r hr σ hopt ε (le_of_not_ge hsmall) (z 0))

theorem barrier_rate_full_support {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hfull : ∀ u, 0 < μ.real {u}) :
    ∃ σ : Kernel S A, ∃ inst : IsMarkovKernel σ,
      letI := inst
      stateValue P σ r γ = topV P r γ ∧
        ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] (ε β : ℝ) (_ : 0 < ε) (_ : 0 < β) (T : ℕ),
          let M := stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ))
          let κ := barrierWeight γ ε M
          let J := barrierObjective (logitReturn P μ γ r) κ
          let z := gradientTrajectory J (1 / β) 0
          gradientSmooth (tableObjective J) β →
          β ≤ 8 * γ / (1-γ)^3 + 2 * κ / (Fintype.card S : ℝ) →
          barrierBudget γ ε M (Fintype.card S : ℝ) (Fintype.card A : ℝ) ≤ (T : ℝ) →
          ∃ ht : 0 < T, (range T).inf' (nonempty_range_iff.mpr ht.ne')
            (fun t => primalCost ρ (topV P r γ) - logitReturn P ρ γ r (z t)) ≤ ε := by
  obtain ⟨f,hf,_⟩ := DiscountedRL.simultaneous P r γ hr hγ hlt inferInstance
  let σ := Kernel.deterministic f (measurable_of_countable f)
  have hv : stateValue P σ r γ = topV P r γ :=
    funext fun s => (hf s).1.trans (hf s).2
  refine ⟨σ,inferInstance,hv,?_⟩
  intro ρ _ ε β he hb T
  exact corollary_10_5 P μ γ hγ hlt r hr ρ σ hv
    (fun u hz => False.elim ((hfull u).ne' hz)) 0 zero_table_uniform ε β he hb T

end BanditRLProof.PolicyGradient
