import BanditRLProof.RL.TableHistory

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77.
Obtain the online transition rule for complete histories and all row assumptions needed for regret.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem history_transition {S A H K : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) (k : Fin K) (h : Fin H)
    (f : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → Fin S → ℝ)
    (hf : ∀ ω v, pastAgrees H k.val (x ω) (a ω) (x v) (a v) →
      (∀ l < H, π ω k.val l = π v k.val l) →
      (∀ j < h.val, x ω k.val j = x v k.val j ∧ a ω k.val j = a v k.val j ∧
      x ω k.val (j+1) = x v k.val (j+1)) →
      x ω k.val h.val = x v k.val h.val ∧ a ω k.val h.val = a v k.val h.val → f ω = f v) :
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    (∫ ω, f ω (x ω k.val (h.val+1)) ∂μ) =
      ∫ ω, ∫ z, f ω z ∂M.P h.val (x ω k.val h.val,a ω k.val h.val) ∂μ := by
  intro μ
  let ν := fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1
  let J := fun ω => rowAddress (x ω) (a ω) k h
  have fixed : ∀ ω z, f (Function.update ω (J ω) z) = f ω := by
    intro ω z
    obtain ⟨hp,hπ,hpast,hnow⟩ := decision_preserved s₀ x a π hr k h ω z
    exact (hf _ _ hp hπ hpast hnow).symm
  calc
    _ = ∫ ω, f ω (ω (J ω)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      exact congrArg (f ω) ((hr k).2.2 ω h).2
    _ = _ := selected_integral ν J (address_preserved s₀ x a π hr k h) f fixed

theorem product_follows_model {S A H K : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) :
    followsModel (Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)) M s₀ H K x a π := by
  intro k hk
  let i : Fin K := ⟨k,hk⟩
  refine ⟨(hr i).1,?_⟩
  intro h hh
  let l : Fin H := ⟨h,hh⟩
  refine ⟨fun ω => ((hr i).2.2 ω l).1,?_⟩
  intro f hf
  apply history_transition M s₀ x a π hr i l (fun ω => f ω (x ω k h,a ω k h))
  intro ω v hp hπ _ step
  have he : (x ω k h,a ω k h) = (x v k h,a v k h) := Prod.ext step.1 step.2
  rw [he,hf ω v hp hπ]

theorem product_experiment {S A H K : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) :
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    let X := fun (h : ℕ) (p : Fin S × Fin A) (i : ℕ) (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) =>
      if hh : h < H then (if hi : i < K then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀
    followsModel μ M s₀ H K x a π ∧
    (∀ h < H, ∀ p i, i < K → Measurable (X h p i)) ∧
    (∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ) ∧
    (∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) ∧
    ∀ ω, readsRows H K (fun j u i => X j u i ω) (x ω) (a ω) := by
  intro μ X
  let I := Fin H × (Fin S × Fin A) × Fin K
  let ν := fun i : I => M.P i.1.val i.2.1
  have coord (h : ℕ) (hh : h < H) (p : Fin S × Fin A) (i : ℕ) (hi : i < K) :
      X h p i = fun ω => ω (⟨h,hh⟩,p,⟨i,hi⟩) := by
    funext ω
    simp only [X,hh,hi,dif_pos]
  refine ⟨product_follows_model M s₀ x a π hr,fun _ _ _ _ _ => measurable_of_finite _,?_,?_,?_⟩
  · intro h hh p n _ hn
    let g : Fin n → I := fun i => (⟨h,hh⟩,p,⟨i.val,lt_of_lt_of_le i.isLt hn⟩)
    have inj : Function.Injective g := by
      intro i j he
      exact Fin.ext (congrArg (fun t : I => t.2.2.val) he)
    have ind : ProbabilityTheory.iIndepFun (fun i : I => fun ω : I → Fin S => ω i) μ :=
      ProbabilityTheory.iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
    have eq : (fun i : Fin n => X h p i.val) = (fun i ω => ω (g i)) :=
      funext fun i => coord h hh p i.val (lt_of_lt_of_le i.isLt hn)
    rw [eq]
    exact ind.precomp inj
  · intro h hh p i hi
    rw [coord h hh p i hi]
    exact (measurePreserving_eval ν (⟨h,hh⟩,p,⟨i,hi⟩)).map_eq
  · intro ω h hh k hk
    let p := (x ω k h,a ω k h)
    let n := stageVisits (x ω) (a ω) h k p
    have hn : n < K := lt_of_le_of_lt (stage_visits_le (x ω) (a ω) h k p) hk
    change x ω k (h+1) = X h p n ω
    rw [coord h hh p n hn]
    exact ((hr ⟨k,hk⟩).2.2 ω ⟨h,hh⟩).2

end BanditRLProof.RL.TabularExploration
