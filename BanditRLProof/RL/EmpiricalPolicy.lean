import BanditRLProof.RL.RegretOnRows
import BanditRLProof.RL.TableTransition

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-77.
Show that the raw-score planning rule depends only on earlier observations and is greedy.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def empiricalPolicy {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ) (δ : ℝ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) : ℕ → Fin S → Fin A :=
  let L := tabularLog S A H K δ
  let N := fun i p => stageVisits x a (H-(i+1)) k p
  let P := fun i p => stageModel x a (H-(i+1)) k p (q k i p)
  let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
  calendarAction M H b P

theorem counts_agree {S A H : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (y : ℕ → ℕ → Fin S) (b : ℕ → ℕ → Fin A) (h k : ℕ) (hh : h < H)
    (hp : pastAgrees H k x a y b) (p : Fin S × Fin A) :
    stageVisits x a h k p = stageVisits y b h k p ∧
    ∀ z, stageTransitions x a h k p z = stageTransitions y b h k p z := by
  constructor
  · unfold stageVisits
    apply pullCount_eq_of_forall_lt
    intro i hi
    obtain ⟨hs,ha,_⟩ := hp i hi h hh
    exact Prod.ext hs ha
  · intro z
    unfold stageTransitions
    apply pullCount_eq_of_forall_lt
    intro i hi
    obtain ⟨hs,ha,hz⟩ := hp i hi h hh
    exact Prod.ext (Prod.ext hs ha) hz

theorem empirical_agrees {S A H : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (y : ℕ → ℕ → Fin S) (b : ℕ → ℕ → Fin A) (h k : ℕ) (hh : h < H)
    (hp : pastAgrees H k x a y b) (p : Fin S × Fin A) (q : Fin S → ℝ) :
    stageModel x a h k p q = stageModel y b h k p q := by
  obtain ⟨hv,ht⟩ := counts_agree x a y b h k hh hp p
  funext z
  simp only [stageModel,hv,ht]

theorem empirical_policy_causal {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ) (δ : ℝ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ) (k : ℕ)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (y : ℕ → ℕ → Fin S) (b : ℕ → ℕ → Fin A)
    (hp : pastAgrees H k x a y b) (h : ℕ) (hh : h < H) :
    empiricalPolicy M H K δ q x a k h = empiricalPolicy M H K δ q y b k h := by
  have date (i : ℕ) : H-(i+1) < H := by omega
  have he : (fun i p => stageVisits x a (H-(i+1)) k p) =
      (fun i p => stageVisits y b (H-(i+1)) k p) := by
    funext i p
    exact (counts_agree x a y b _ k (date i) hp p).1
  have pe : (fun i p => stageModel x a (H-(i+1)) k p (q k i p)) =
      (fun i p => stageModel y b (H-(i+1)) k p (q k i p)) := by
    funext i p
    exact empirical_agrees x a y b _ k (date i) hp p _
  unfold empiricalPolicy
  simp only [show ∀ i p, stageVisits x a (H-(i+1)) k p =
    stageVisits y b (H-(i+1)) k p from fun i p => congrFun (congrFun he i) p,
    show ∀ i p, stageModel x a (H-(i+1)) k p (q k i p) =
      stageModel y b (H-(i+1)) k p (q k i p) from fun i p => congrFun (congrFun pe i) p]

theorem empirical_policy_greedy {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ) (δ : ℝ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ k < K, ∀ i < H, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < K, ∀ i < H, ∀ p, ∑ z, q k i p z = 1) (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) (hk : k < K) :
    greedyEpisode H K δ M x a k (empiricalPolicy M H K δ q x a k) := by
  exact selected_episode H K δ M x a k (q k) (hq k hk) (ht k hk)

end BanditRLProof.RL.TabularExploration
