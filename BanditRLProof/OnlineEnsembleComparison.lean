import BanditRLProof.OnlineEnsembleRun

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-90.
Bound the signed fees and prove the required comparison for every expert whose ball contains the comparator.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem ensemble_fees {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {d T : ℕ} {V : Fin d → Domain E} {η c : Fin d → ℝ}
    {m : Fin d} {α : ℝ} {f : ℕ → E → EReal} {p : ℕ → Fin d → ℝ} {y : ℕ → Fin d → E} {g : ℕ → E}
    (run : ensembleRun V η c m α f p y g T)
    {r : Fin d → ℝ} {L : ℝ≥0} (hr : ∀ i, 0 < r i)
    (hv : ∀ i, (V i).carrier = Metric.closedBall 0 (r i))
    (hc : ∀ i, c i = (L : ℝ) * r i)
    (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L)
    (t : ℕ) (ht : t < T) (i : Fin d) :
    |ensembleCharge (g t) (y t) i| ≤ c i := by
  rw [hc]
  exact ensemble_price (hl t ht) (run.2.2 t ht).1
    (advice_feasible (run.1 i) (hr i).le (hv i) t ht.le)

theorem ensemble_admissible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {d T : ℕ} {V : Fin d → Domain E} {η c : Fin d → ℝ}
    {m : Fin d} {α : ℝ} {f : ℕ → E → EReal} {p : ℕ → Fin d → ℝ} {y : ℕ → Fin d → E} {g : ℕ → E}
    (run : ensembleRun V η c m α f p y g T)
    {r : Fin d → ℝ} {L : ℝ≥0} (hr : ∀ i, 0 < r i)
    (hv : ∀ i, (V i).carrier = Metric.closedBall 0 (r i)) (hL : 0 < L)
    (hc : ∀ i, c i = (L : ℝ) * r i)
    (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L)
    (hm : ∀ i, c m ≤ c i) (ha : 0 < α) :
    scalePlay α c (fun t => ensembleCharge (g t) (y t)) p T := by
  have hc' (i : Fin d) : 0 < c i := by
    rw [hc]
    exact mul_pos (NNReal.coe_pos.mpr hL) (hr i)
  obtain ⟨hs,hx⟩ := ensemble_probability run hc' hm 0 (Nat.zero_le _)
  exact ⟨ha,hc',hs,hx,fun t ht =>
    ⟨ensemble_fees run hr hv hc hl t ht,(run.2.2 t ht).2⟩⟩

theorem ensemble_expert_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {d T : ℕ} {V : Fin d → Domain E} {η c : Fin d → ℝ}
    {m : Fin d} {α : ℝ} {f : ℕ → E → EReal} {p : ℕ → Fin d → ℝ} {y : ℕ → Fin d → E} {g : ℕ → E}
    (run : ensembleRun V η c m α f p y g T)
    {r : Fin d → ℝ} {L : ℝ≥0} (hr : ∀ i, 0 < r i)
    (hv : ∀ i, (V i).carrier = Metric.closedBall 0 (r i)) (hL : 0 < L)
    (hc : ∀ i, c i = (L : ℝ) * r i)
    (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L)
    (hT : 0 < T)
    (hη : ∀ i, η i = r i / ((L : ℝ) * Real.sqrt T)) (u : E)
    (j : Fin d) (hu : ‖u‖ ≤ r j) :
    (∑ t ∈ range T, inner ℝ (g t) (y t j - u)) ≤ c j * Real.sqrt T := by
  have h := run.1 j
  rw [hη] at h
  rw [hc,mul_comm (L : ℝ)]
  exact advice_bound hT (hr j) (NNReal.coe_pos.mpr hL) (hv j) h
    (fun t ht => ensemble_norm (hl t ht) (run.2.2 t ht).1) u hu

theorem ensemble_comparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {d T : ℕ} {V : Fin d → Domain E} {η c : Fin d → ℝ}
    {m : Fin d} {α : ℝ} {f : ℕ → E → EReal} {p : ℕ → Fin d → ℝ} {y : ℕ → Fin d → E} {g : ℕ → E}
    (run : ensembleRun V η c m α f p y g T)
    {r : Fin d → ℝ} {L : ℝ≥0} (hr : ∀ i, 0 < r i)
    (hv : ∀ i, (V i).carrier = Metric.closedBall 0 (r i)) (hL : 0 < L)
    (hc : ∀ i, c i = (L : ℝ) * r i)
    (hl : ∀ t < T, SourceLipschitzOn (f t) Set.univ L)
    (hT : 0 < T)
    (hη : ∀ i, η i = r i / ((L : ℝ) * Real.sqrt T)) (u : E)
    (j : Fin d) (hu : ‖u‖ ≤ r j) :
    (∑ t ∈ range T, ((f t (ensembleMix (p t) (y t))).toReal - (f t u).toReal)) ≤
      (∑ t ∈ range T, ((∑ i, ensembleCharge (g t) (y t) i * p t i) - ensembleCharge (g t) (y t) j)) +
      c j * Real.sqrt T := by
  have h := ensemble_transfer p y g f j u
    (fun t ht z => (hl t ht).1 z (Set.mem_univ z)) (fun t ht => (run.2.2 t ht).1)
  exact h.trans (add_le_add le_rfl (ensemble_expert_bound run hr hv hL hc hl hT hη u j hu))

end BanditRL.OnlineEnsemble
