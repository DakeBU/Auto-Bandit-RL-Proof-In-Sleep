import BanditRLProof.OnlineProjectedAdvice

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-90.
Construct the joint update and show that the next actions depend only on earlier feedback.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

def ensembleRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} (V : Fin d → Domain E) (η c : Fin d → ℝ) (m : Fin d) (α : ℝ)
    (f : ℕ → E → EReal) (p : ℕ → Fin d → ℝ) (y : ℕ → Fin d → E) (g : ℕ → E) (T : ℕ) : Prop :=
  (∀ i, projectedAdvice (V i) (η i) g (fun t => y t i) T) ∧ p 0 = scaleSeed c m ∧
  ∀ t < T, g t ∈ SourceSubdifferential (f t) (ensembleMix (p t) (y t)) ∧
    scaleStep α c (ensembleCharge (g t) (y t)) (p t) (p (t+1))

theorem ensemble_probability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d T : ℕ} {V : Fin d → Domain E} {η c : Fin d → ℝ} {m : Fin d} {α : ℝ}
    {f : ℕ → E → EReal} {p : ℕ → Fin d → ℝ} {y : ℕ → Fin d → E} {g : ℕ → E}
    (run : ensembleRun V η c m α f p y g T)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i) (t : ℕ) (ht : t ≤ T) :
    p t ∈ nonnegativeMassSimplex d 1 ∧ ∀ i, 0 < p t i := by
  induction t with
  | zero =>
    rw [run.2.1]
    obtain ⟨hs,hx,_⟩ := scale_seed_valid m hc hm
    exact ⟨hs,fun i => (hx i).1.trans_le (hx i).2⟩
  | succ t ih =>
    obtain ⟨hs,hx⟩ := ih (Nat.le_of_lt ht)
    have next := (scale_step_exact α c _ _ _ hc hs hx).mp (run.2.2 t ht).2
    exact ⟨next.1,next.2.1⟩

theorem ensemble_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} (V : Fin d → Domain E) (η c : Fin d → ℝ) (m : Fin d) (α : ℝ)
    (f : ℕ → E → EReal) (T : ℕ) (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i)
    (pick : ℕ → E → E) (hs : ∀ t < T, ∀ z, pick t z ∈ SourceSubdifferential (f t) z) :
    ∃ p y g, ensembleRun V η c m α f p y g T ∧
      ∀ t < T, g t = pick t (ensembleMix (p t) (y t)) := by
  let W := {q : Fin d → ℝ // q ∈ nonnegativeMassSimplex d 1 ∧ ∀ i, 0 < q i}
  have advance (q : W) (z : Fin d → ℝ) : ∃ q' : W, scaleStep α c z q.1 q'.1 := by
    obtain ⟨q',hq',_⟩ := scale_step_unique α c z q.1 hc q.2.1 q.2.2
    have h := (scale_step_exact α c z q.1 q' hc q.2.1 q.2.2).mp hq'
    exact ⟨⟨q',h.1,h.2.1⟩,hq'⟩
  choose next hnext using advance
  obtain ⟨hb,hpos,_⟩ := scale_seed_valid m hc hm
  let b : W := ⟨scaleSeed c m,hb,fun i => (hpos i).1.trans_le (hpos i).2⟩
  let stepBoth (t : ℕ) (q : W × (Fin d → E)) : W × (Fin d → E) :=
    let v := pick t (ensembleMix q.1.1 q.2)
    (next q.1 (ensembleCharge v q.2),fun i => project (V i) (q.2 i - η i • v))
  let state : ℕ → W × (Fin d → E) := Nat.rec (motive := fun _ => W × (Fin d → E))
    (b,fun _ => 0) stepBoth
  let p := fun t => (state t).1.1
  let y := fun t => (state t).2
  let g := fun t => pick t (ensembleMix (p t) (y t))
  refine ⟨p,y,g,⟨fun i => ⟨rfl,fun t _ => rfl⟩,rfl,?_⟩,fun t _ => rfl⟩
  intro t ht
  exact ⟨hs t ht _,hnext (state t).1 (ensembleCharge (g t) (y t))⟩

theorem ensemble_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d T : ℕ} {V : Fin d → Domain E} {η c : Fin d → ℝ} {m : Fin d} {α : ℝ}
    {f : ℕ → E → EReal} {p : ℕ → Fin d → ℝ} {y : ℕ → Fin d → E} {g : ℕ → E}
    {f' : ℕ → E → EReal} {p' : ℕ → Fin d → ℝ} {y' : ℕ → Fin d → E} {g' : ℕ → E}
    (run : ensembleRun V η c m α f p y g T)
    (run' : ensembleRun V η c m α f' p' y' g' T)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i) {t : ℕ} (ht : t ≤ T)
    (hs : ∀ s < t, ensembleMix (p s) (y s) = ensembleMix (p' s) (y' s) → g s = g' s) :
    p t = p' t ∧ y t = y' t := by
  induction t with
  | zero =>
    refine ⟨run.2.1.trans run'.2.1.symm,?_⟩
    exact funext fun i => (run.1 i).1.trans (run'.1 i).1.symm
  | succ t ih =>
    obtain ⟨hp,hy⟩ := ih (Nat.le_of_lt ht) (fun s h => hs s (Nat.lt_succ_of_lt h))
    have hg := hs t (Nat.lt_succ_self _) (by rw [hp,hy])
    obtain ⟨hps,hpos⟩ := ensemble_probability run hc hm t (Nat.le_of_lt ht)
    constructor
    · have h1 := (run.2.2 t ht).2
      have h2 := (run'.2.2 t ht).2
      rw [← hp, ← hy, ← hg] at h2
      exact (scale_step_unique α c _ (p t) hc hps hpos).unique h1 h2
    · funext i
      have e : y (t+1) i = _ := (run.1 i).2 t ht
      have e' : y' (t+1) i = _ := (run'.1 i).2 t ht
      simp only [e,e',hy,hg]

end BanditRL.OnlineEnsemble
