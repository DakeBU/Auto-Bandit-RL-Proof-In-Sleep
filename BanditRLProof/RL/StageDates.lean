import BanditRLProof.RL.StageSelection

/-!
Agarwal et al., June 27, 2026, pp. 9–10 and 15. Give equation (1.8)
in calendar order, including the alternative last-reward initialization.
The general recursion uses suprema. Optimality needs a measurable
maximizer and measurable envelopes. Finite actions supply both.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ)

def reverseData : Model S A where
  P n := M.P (H-1-n)
  prob n := M.prob (H-1-n)
  r n := M.r (H-1-n)
  meas n := M.meas (H-1-n)
  bounds n := M.bounds (H-1-n)

def atStage (h : ℕ) := bell (reverseData M H) (H-h)

def fromLast : ℕ → S × A → ℝ
  | 0 => M.r (H-1)
  | n+1 => fun x => M.r (H-1-(n+1)) x +
      ∫ s, envelope (fromLast n) s ∂M.P (H-1-(n+1)) x

def chooses (f : ℕ → S → A) : Prop :=
  ∀ h < H, ∀ s a, atStage M H h (s,a) ≤ atStage M H h (s,f h s)

def dated (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)) : Rule S A :=
  byState (fun n => f (H-1-n)) (fun n => hf (H-1-n))

def datesAgree : Prop :=
  (∀ x, atStage M H H x = 0) ∧
  (∀ h < H, ∀ x, atStage M H h x =
    M.r h x + ∫ s, envelope (atStage M H (h+1)) s ∂M.P h x) ∧
  (∀ h < H, atStage M H h = fromLast M H (H-1-h))

def achieves (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)) : Prop :=
  ∀ h ≤ H, ∀ p,
    (∀ x, IsGreatest (Set.range (fun π => runQ (reverseData M H) π (H-h) p x))
      (atStage M H h x) ∧
      runQ (reverseData M H) (dated H f hf) (H-h) p x = atStage M H h x) ∧
    (∀ s, IsGreatest (Set.range (fun π => runV (reverseData M H) π (H-h) p s))
      (envelope (atStage M H h) s) ∧
      runV (reverseData M H) (dated H f hf) (H-h) p s = envelope (atStage M H h) s)

/-- A zero terminal value and a last-reward seed give the same earlier tables. -/
theorem switch_seed [Nonempty A] : datesAgree M H := by
  have seed (k : ℕ) : bell (reverseData M H) (k+1) = fromLast M H k := by
    induction k with
    | zero =>
      funext x
      simp [bell,envelope,fromLast,reverseData]
    | succ k ih =>
      funext x
      rw [bell,ih,fromLast]
      rfl
  refine ⟨fun x => by simp [atStage,bell],?_,?_⟩
  · intro h hh x
    unfold atStage
    rw [show H-h = H-(h+1)+1 by omega,bell]
    simp only [reverseData,show H-1-(H-(h+1)) = h by omega]
  · intro h hh
    rw [atStage,show H-h = H-1-h+1 by omega,seed]

/-- Any measurable exact maximizer attains both values after every fixed prefix. -/
theorem greedy_dates [Nonempty A] (hH : 0 < H)
    (hm : ∀ h ≤ H, Measurable (envelope (atStage M H h)))
    (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (hg : chooses M H f) : achieves M H f hf := by
  let B := reverseData M H
  let g := fun k => f (H-1-k)
  have hsel (k : ℕ) (hk : k < H) (s : S) (a : A) :
      bell B (k+1) (s,a) ≤ bell B (k+1) (s,g k s) := by
    have h := hg (H-1-k) (by omega) s a
    unfold atStage at h
    rw [show H-(H-1-k) = k+1 by omega] at h
    exact h
  have hreg : regular B H := by
    constructor
    · intro k hk
      have h := hm (H-k) (Nat.sub_le _ _)
      rw [atStage,show H-(H-k) = k by omega] at h
      exact h
    · intro ε he
      refine ⟨g,fun k => hf _,?_⟩
      intro k hk s
      exact (ciSup_le (hsel k hk s)).trans (le_add_of_nonneg_right he.le)
  have hd := (finite_optimum B H inferInstance hH hreg).2.2.2.2 g (fun k => hf _) hsel
  intro h _ p
  obtain ⟨hv,hq⟩ := hd (H-h) (Nat.sub_le _ _) p
  constructor
  · intro x
    refine ⟨⟨⟨dated H f hf,hq x⟩,?_⟩,hq x⟩
    rintro _ ⟨π,rfl⟩
    exact (policy_upper B π hreg (H-h) (Nat.sub_le _ _)).1 p x
  · intro s
    refine ⟨⟨⟨dated H f hf,hv s⟩,?_⟩,hv s⟩
    rintro _ ⟨π,rfl⟩
    exact (policy_upper B π hreg (H-h) (Nat.sub_le _ _)).2 p s

/-- A finite action set permits every measurable choice among tied maximizers. -/
theorem finite_dates [Finite A] [Nonempty A] (hH : 0 < H) :
    (∀ h ≤ H, ∀ s, IsGreatest (Set.range (fun a => atStage M H h (s,a)))
        (envelope (atStage M H h) s)) ∧
      (∃ f, (∀ h, Measurable (f h)) ∧ chooses M H f) ∧
      ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
        chooses M H f → achieves M H f hf := by
  let B := reverseData M H
  refine ⟨?_,?_,greedy_dates M H hH (fun h _ => (countable_actions B H).1 (H-h) (Nat.sub_le _ _))⟩
  · intro h _ s
    letI := Fintype.ofFinite A
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (fun b => atStage M H h (s,b)) Finset.univ_nonempty
    have hu := (envelope_bounds (bell_bounds B (countable_actions B H) (H-h) (Nat.sub_le _ _)) s).2
    refine ⟨⟨a,(hu a).antisymm (ciSup_le fun b => ha b (Finset.mem_univ b))⟩,?_⟩
    rintro _ ⟨b,rfl⟩
    exact hu b
  · obtain ⟨f,hf,hg⟩ := finite_selector B
    refine ⟨fun h => f (H-1-h),fun _ => hf _,?_⟩
    intro h hh s a
    unfold atStage
    rw [show H-h = H-1-h+1 by omega]
    exact hg _ s a

end BanditRLProof.StageControl
