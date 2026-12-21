import BanditRLProof.LowerBounds.AdaptiveSearch
import BanditRLProof.RL.TreeExposure
import BanditRLProof.RL.TreeOptimalValue
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 201–206. Fixed-budget identification for the adjusted model.
The bound assumes the separated family and concerns a single action guess.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds
noncomputable section
namespace BanditRLProof.LinearTree

/-- A query on the public domain at a valid date with a listed history and an action. -/
abbrev LayerQuery (A : Type*) (H : ℕ) :=
  {z : Fin H × PathState A × A // listed z.1.val (view z.2.1)}

/-- The full successor returned by the simulator. -/
def nextReply {A : Type*} [DecidableEq A] {H : ℕ} (k : A) (q : LayerQuery A H) :=
  pathNext k q.val.2.1 q.val.2.2

/-- Adjusted reward mean at the queried date. -/
def meanReply {A : Type*} [DecidableEq A] {H d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k : A) (q : LayerQuery A H) : ℝ :=
  adjustedMean ρ v k H q.val.1.val (view q.val.2.1) q.val.2.2

theorem model_reply :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    {d H : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) (k : A) (q : LayerQuery A H),
    let M := adjustedMDP ρ v k H
    M.transition q.val.2 = Measure.dirac (nextReply k q) ∧
    M.reward q.val.2.1 q.val.2.2 = meanReply ρ v k q := by
  intro A _ _ _ _ _ _ d H ρ v k q M
  letI : Nonempty A := ⟨k⟩
  constructor
  · simp only [M,adjustedMDP,Kernel.deterministic_apply,nextReply]
  · let h := q.val.1.val
    let s := q.val.2.1
    let a := q.val.2.2
    change adjustedMean ρ v k H ((view s).getD []).length (view s) a =
      adjustedMean ρ v k H h (view s) a
    have hs : listed h (view s) := q.property
    cases he : view s with
    | none => simp [adjustedMean,treeNext,terminal_max]
    | some l =>
      rw [he] at hs
      simp [show l.length = h from hs.1]

theorem tree_total :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    {d H : ℕ} [MeasurableSpace (LayerQuery A H)] [MeasurableSingletonClass (LayerQuery A H)]
    {X : Type*} [MeasurableSpace X] (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (D : SearchRule A (LayerQuery A H) (PathState A) X)
      (ν : Measure X) [IsProbabilityMeasure ν] (n m : ℕ), 0 < m → m ≤ H →
      (∑ k, ∫ x, recovery D nextReply (meanReply ρ v) k n x ∂ν) ≤
        1 + n * ((m:ℝ) + Fintype.card A * (3/4 * (1/2:ℝ)^m)) := by
  intro A _ _ _ _ _ _ d H _ _ X _ ρ v hv D ν _ n m hm hH
  let s₀ := fun q : LayerQuery A H => encode (referenceNext (view q.val.2.1) q.val.2.2)
  let r₀ := fun q : LayerQuery A H => referenceMean ρ H q.val.1.val (view q.val.2.1) q.val.2.2
  let E := fun q : LayerQuery A H => exposed m (view q.val.2.1) q.val.2.2
  let δ := 3/2 * (1/2:ℝ)^m
  have hc : ∀ q k, k ∉ E q →
      nextReply k q = s₀ q ∧ |meanReply ρ v k q - r₀ q| ≤ δ := by
    intro q k hk
    obtain ⟨ht,hr⟩ := (outside_exposed ρ v hv H q.val.1.val m (view q.val.2.1) q.val.2.2
      hm hH q.val.1.isLt q.property).2 k hk
    exact ⟨congrArg encode ht,hr⟩
  have he := seeded_sum D nextReply (meanReply ρ v) s₀ r₀ E m δ
    (by unfold δ; positivity) (fun _ => exposed_size hm _ _) hc n ν
  rw [show δ / 2 = 3/4 * (1/2:ℝ)^m by unfold δ;ring] at he
  exact he

theorem budget_arithmetic (N n m : ℕ) (hm : 0 < m) (hN : 20 ≤ N) (hmN : 2^m ≤ N)
    (hb : (N:ℝ)/10 ≤ 1 + n * ((m:ℝ) + N * (3/4 * (1/2:ℝ)^m))) :
    2^m ≤ 40*n*m := by
  have ha : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (2:ℝ)^m ≤ N := by exact_mod_cast hmN
  have hpos : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : ((N:ℝ)/20) * 2^m ≤ n * (2 * N * (m:ℝ)) := by
    calc
      _ ≤ (n * ((m:ℝ) + N * (3/4 * (1/2:ℝ)^m))) * 2^m :=
        mul_le_mul_of_nonneg_right (by linarith only [hb,ha]) (by positivity)
      _ = n * ((m:ℝ)*2^m + N*(3/4)) := by
        have he : (1/2:ℝ)^m * 2^m = 1 := by rw [← mul_pow];norm_num
        linear_combination (n:ℝ)*N*(3/4)*he
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) m),
          mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) N),ha]
  have hz : (0:ℝ) < N := by linarith
  have hr : (2:ℝ)^m ≤ 40*n*m := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hu]
  exact_mod_cast hr

theorem tree_budget :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    {d H : ℕ} [MeasurableSpace (LayerQuery A H)] [MeasurableSingletonClass (LayerQuery A H)]
    {X : Type*} [MeasurableSpace X] (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (D : SearchRule A (LayerQuery A H) (PathState A) X)
      (ν : Measure X) [IsProbabilityMeasure ν] (n m : ℕ), 0 < m → m ≤ H →
      20 ≤ Fintype.card A → 2^m ≤ Fintype.card A →
      (∀ k, (1:ℝ)/10 ≤ ∫ x, recovery D nextReply (meanReply ρ v) k n x ∂ν) →
      2^m ≤ 40*n*m := by
  intro A _ _ _ _ _ _ d H _ _ X _ ρ v hv D ν _ n m hm hH hN hpow hs
  apply budget_arithmetic (Fintype.card A) n m hm hN hpow
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hs k)).trans
    (tree_total ρ v hv D ν n m hm hH)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith only [h]

end BanditRLProof.LinearTree
