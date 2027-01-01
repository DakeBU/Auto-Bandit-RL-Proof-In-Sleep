import BanditRLProof.OnlineDoublingGuarantee

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-91.
Allow a different step for each expert at each round and identify the fixed schedule as an exact special case.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

def scheduledRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (R : ℝ) (hR : 0 < R) (L : ℝ≥0) (ρ : ℕ → Fin (n + 1) → ℝ) (α : ℝ)
    (f : ℕ → E → EReal) (p : ℕ → Fin (n + 1) → ℝ) (y : ℕ → Fin (n + 1) → E)
    (g : ℕ → E) (T : ℕ) : Prop :=
  let c := (fun i : Fin (n + 1) => (L : ℝ) * gridRadius R i.val)
  y 0 = 0 ∧ p 0 = scaleSeed c 0 ∧
  ∀ t < T, g t ∈ SourceSubdifferential (f t) (ensembleMix (p t) (y t)) ∧
    scaleStep α c (ensembleCharge (g t) (y t)) (p t) (p (t+1)) ∧
    ∀ i, y (t+1) i = project (doublingBall E R hR i.val) (y t i - ρ t i • g t)

theorem scheduled_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) (L : ℝ≥0) (η : Fin (n + 1) → ℝ) (α : ℝ)
    (f : ℕ → E → EReal) (p : ℕ → Fin (n + 1) → ℝ) (y : ℕ → Fin (n + 1) → E) (g : ℕ → E) :
    scheduledRun R hR L (fun _ => η) α f p y g T ↔ doublingRun R hR L η α f p y g T := by
  constructor
  · intro h
    refine ⟨fun i => ⟨?_,fun t ht => (h.2.2 t ht).2.2 i⟩,h.2.1,?_⟩
    · exact congrFun h.1 i
    · exact fun t ht => ⟨(h.2.2 t ht).1,(h.2.2 t ht).2.1⟩
  · intro h
    refine ⟨funext fun i => (h.1 i).1,h.2.1,?_⟩
    exact fun t ht => ⟨(h.2.2 t ht).1,(h.2.2 t ht).2,fun i => (h.1 i).2 t ht⟩

theorem scheduled_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    (ρ : ℕ → Fin (n + 1) → ℝ) (α : ℝ) (f : ℕ → E → EReal)
    (hs : ∀ t < T, ∀ x, (SourceSubdifferential (f t) x).Nonempty) :
    ∃ p y g, scheduledRun R hR L ρ α f p y g T ∧
      (∀ t < T, g t = currentSubgradient (f t) (ensembleMix (p t) (y t))) ∧
      ∀ t ≤ T, p t ∈ nonnegativeMassSimplex (n+1) 1 ∧ ∀ i, 0 < p t i := by
  let c := fun i : Fin (n+1) => (L:ℝ) * gridRadius R i.val
  obtain ⟨hc,hm⟩ := doubling_min n hR hL
  let W := {q : Fin (n+1) → ℝ // q ∈ nonnegativeMassSimplex (n+1) 1 ∧ ∀ i, 0 < q i}
  have advance (q : W) (z : Fin (n+1) → ℝ) : ∃ q' : W, scaleStep α c z q.1 q'.1 := by
    obtain ⟨q',hq',_⟩ := scale_step_unique α c z q.1 hc q.2.1 q.2.2
    have h := (scale_step_exact α c z q.1 q' hc q.2.1 q.2.2).mp hq'
    exact ⟨⟨q',h.1,h.2.1⟩,hq'⟩
  choose next hnext using advance
  obtain ⟨hb,hpos,_⟩ := scale_seed_valid 0 hc hm
  let b : W := ⟨scaleSeed c 0,hb,fun i => (hpos i).1.trans_le (hpos i).2⟩
  let update (t : ℕ) (q : W × (Fin (n+1) → E)) : W × (Fin (n+1) → E) :=
    let v := currentSubgradient (f t) (ensembleMix q.1.1 q.2)
    (next q.1 (ensembleCharge v q.2),
      fun i => project (doublingBall E R hR i.val) (q.2 i - ρ t i • v))
  let state : ℕ → W × (Fin (n+1) → E) :=
    Nat.rec (motive := fun _ => W × (Fin (n+1) → E)) (b,fun _ => 0) update
  let p := fun t => (state t).1.1
  let y := fun t => (state t).2
  let g := fun t => currentSubgradient (f t) (ensembleMix (p t) (y t))
  refine ⟨p,y,g,⟨rfl,rfl,?_⟩,fun t _ => rfl,fun t _ => (state t).1.2⟩
  intro t ht
  refine ⟨?_,hnext (state t).1 (ensembleCharge (g t) (y t)),fun _ => rfl⟩
  have h := hs t ht (ensembleMix (p t) (y t))
  change currentSubgradient _ _ ∈ _
  rw [currentSubgradient, dif_pos h]
  exact Classical.choose_spec h

theorem scheduled_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {n T : ℕ} {R : ℝ} (hR : 0 < R) {L : ℝ≥0} (hL : 0 < L)
    {ρ ρ' : ℕ → Fin (n + 1) → ℝ} {α : ℝ} {f f' : ℕ → E → EReal}
    {p p' : ℕ → Fin (n + 1) → ℝ} {y y' : ℕ → Fin (n + 1) → E} {g g' : ℕ → E}
    (run : scheduledRun R hR L ρ α f p y g T)
    (run' : scheduledRun R hR L ρ' α f' p' y' g' T)
    (hg : ∀ t < T, g t = currentSubgradient (f t) (ensembleMix (p t) (y t)))
    (hg' : ∀ t < T, g' t = currentSubgradient (f' t) (ensembleMix (p' t) (y' t)))
    {t : ℕ} (ht : t ≤ T) (he : ∀ s < t, f s = f' s ∧ ρ s = ρ' s) :
    p t = p' t ∧ y t = y' t ∧ ensembleMix (p t) (y t) = ensembleMix (p' t) (y' t) := by
  obtain ⟨hc,hm⟩ := doubling_min n hR hL
  have joint : p t = p' t ∧ y t = y' t ∧ p t ∈ nonnegativeMassSimplex (n+1) 1 ∧
      ∀ i, 0 < p t i := by
    induction t with
    | zero =>
      obtain ⟨hb,hpos,_⟩ := scale_seed_valid 0 hc hm
      rw [run.2.1,run'.2.1,run.1,run'.1]
      exact ⟨rfl,rfl,hb,fun i => (hpos i).1.trans_le (hpos i).2⟩
    | succ t ih =>
      obtain ⟨hp,hy,hps,hpos⟩ :=
        ih (Nat.le_of_lt ht) (fun s h => he s (Nat.lt_succ_of_lt h))
      obtain ⟨hf,hρ⟩ := he t (Nat.lt_succ_self _)
      have hv : g t = g' t := by rw [hg t ht,hg' t ht,hp,hy,hf]
      obtain ⟨_,h1,hy1⟩ := run.2.2 t ht
      obtain ⟨_,h2,hy2⟩ := run'.2.2 t ht
      rw [← hp, ← hy, ← hv] at h2
      have next := (scale_step_exact α _ _ _ _ hc hps hpos).mp h1
      refine ⟨(scale_step_unique α _ _ _ hc hps hpos).unique h1 h2,?_,next.1,next.2.1⟩
      funext i
      rw [hy1 i,hy2 i,hy,hρ,hv]
  exact ⟨joint.1,joint.2.1,by rw [joint.1,joint.2.1]⟩

end BanditRL.OnlineEnsemble
