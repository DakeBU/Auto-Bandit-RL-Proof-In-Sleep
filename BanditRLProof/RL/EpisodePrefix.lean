import BanditRLProof.RL.SampleGradient
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
After Lemma 9.5. Stop the episode before observation T, cutting every future at the same endpoint. Identify the shared missing future and prove dependence only on the observed prefix.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

def episodePay {X : Type*} (r : X → ℝ) (γ : ℝ) (T t : ℕ) (ω : ℕ → X) : ℝ :=
  ∑ i ∈ range (T-t), γ ^ i * r (ω (t+i))

def episodeVector {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : X → ℝ) (γ : ℝ) (w : X → E) (T : ℕ) (ω : ℕ → X) : E :=
  ∑ t ∈ range T, γ ^ t • (episodePay r γ T t ω • w (ω t))

theorem future_episode_split {X : Type*} (r : X → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hg : 0 ≤ γ) (hl : γ < 1)
    (T t : ℕ) (ht : t ≤ T) (ω : ℕ → X) :
    futurePay r γ t ω =
      episodePay r γ T t ω + γ ^ (T-t) * futurePay r γ T ω := by
  have h := split_return r γ hr hg hl (T-t) (fun i => ω (t+i))
  simpa only [futurePay,episodePay,← Nat.add_assoc,Nat.add_sub_of_le ht] using h

theorem episode_difference {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : X → ℝ) (γ : ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hg : 0 ≤ γ) (hl : γ < 1)
    (w : X → E) (T : ℕ) (ω : ℕ → X) :
    (∑ t ∈ range T, γ ^ t • (futurePay r γ t ω • w (ω t))) - episodeVector r γ w T ω =
      (γ ^ T * futurePay r γ T ω) • ∑ t ∈ range T, w (ω t) := by
  unfold episodeVector
  rw [← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have he := (mem_range.mp ht).le
  rw [future_episode_split r γ hr hg hl T t he ω, add_smul,smul_add,add_sub_cancel_left,
    smul_smul,← mul_assoc,← pow_add,Nat.add_sub_of_le he]

theorem episode_only_prefix {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : X → ℝ) (γ : ℝ) (w : X → E) (T : ℕ)
    (ω χ : ℕ → X) (h : ∀ i < T, ω i = χ i) :
    episodeVector r γ w T ω = episodeVector r γ w T χ := by
  unfold episodeVector
  apply Finset.sum_congr rfl
  intro t ht
  have he : episodePay r γ T t ω = episodePay r γ T t χ := by
    unfold episodePay
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [h (t+j) (by omega)]
  rw [he,h t (mem_range.mp ht)]

end BanditRLProof.PolicyGradient
