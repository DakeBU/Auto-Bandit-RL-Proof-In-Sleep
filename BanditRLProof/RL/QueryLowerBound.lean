import BanditRLProof.LowerBounds.InstanceDependent
import BanditRLProof.LowerBounds.FiniteDiscreteKL
import BanditRLProof.RL.ComponentBounds
/-!
Agarwal et al., June 27, 2026, Theorem 2.7, p. 27.
Count every draw through the last query, including the initial one. Query
choices and the reported table may be randomized. We fix a common reward
on all models and restrict the discount to the interval from one half to one,
excluding one. The bound is for a deterministic positive query budget.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds
open scoped ENNReal
noncomputable section
namespace BanditRLProof.DiscountedRL
namespace Query

/-- A state and an action. State zero is reserved for absorption in the test family. -/
abbrev Pair (m a : ℕ) := Fin (m+1) × Fin a
/-- A single index for a possible query. -/
abbrev Arm (m a : ℕ) := Fin ((m+1)*a)
/-- The history ends at index t and therefore contains t plus one queries. -/
abbrev Trace (m a t : ℕ) := History.FinitePairHistory (Arm m a) (Fin (m+1)) t

/-- Known reward shared by every instance. Only state zero pays nothing. -/
def gain {m a : ℕ} (x : Pair m a) : ℝ := if x.1 = 0 then 0 else 1

/-- Use the existing bandit history process with a successor state as its observation. -/
def oracle {m a : ℕ} (P : Kernel (Pair m a) (Fin (m+1))) :
    Kernel (Arm m a) (Fin (m+1)) :=
  ⟨fun i => P (finProdFinEquiv.symm i),measurable_of_countable _⟩

instance {m a : ℕ} (P : Kernel (Pair m a) (Fin (m+1))) [IsMarkovKernel P] :
    IsMarkovKernel (oracle P) := by
  constructor
  intro i
  change IsProbabilityMeasure (P (finProdFinEquiv.symm i))
  infer_instance

/-- Uniform accuracy of the reported table over all Markov transition kernels with this reward. -/
def accurate {m a t : ℕ} (γ ε δ : ℝ)
    (alg : Thompson.HistoryAlgorithm (Arm m a) (Fin (m+1)))
    (report : Kernel (Trace m a t) (Pair m a → ℝ)) [IsMarkovKernel report] : Prop :=
  ∀ (P : Kernel (Pair m a) (Fin (m+1))) [IsMarkovKernel P],
    let μ := canonicalBanditHistoryMeasure alg (oracle P) t
    1-δ ≤ (μ ⊗ₘ report).real {z | ‖z.2 - topQ P gain γ‖ ≤ ε}

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

/-- Raise the survival probability at a single pair. -/
def boost (γ ε : ℝ) := γ + 32*ε*(1-γ)^2

/-- The alternative stays below one and retains at least half the original failure probability. -/
theorem boost_bounds (hg : 1/2 ≤ γ) (hlt : γ < 1) (he : 0 < ε) (he' : ε < 1/64) :
    γ < boost γ ε ∧ boost γ ε < 1 ∧ (1-γ)/2 ≤ 1 - boost γ ε := by
  have hd := sub_pos.mpr hlt
  have hh : 32*ε*(1-γ) ≤ 1/2 := by
    calc
      _ ≤ 32*ε*1 := by gcongr; linarith
      _ ≤ _ := by linarith
  have hk := mul_le_mul_of_nonneg_right hh hd.le
  unfold boost
  exact ⟨lt_add_of_pos_right _ (by positivity),by linarith only [hk,hd],by linarith only [hk]⟩

/-- The discounted returns differ by more than twice the error tolerance. -/
theorem jump (hg : 1/2 ≤ γ) (hlt : γ < 1) (he : 0 < ε) (he' : ε < 1/64) :
    2*ε < 1/(1-γ*boost γ ε) - 1/(1-γ*γ) := by
  obtain ⟨ha,hb,_⟩ := boost_bounds hg hlt he he'
  have hd := sub_pos.mpr hlt
  have hp : 0 < γ := by linarith
  have h₁ : 0 < 1-γ*boost γ ε := sub_pos.mpr ((mul_lt_mul_of_pos_left hb hp).trans
    (by linarith))
  have h₂ : 1-γ*boost γ ε ≤ 1-γ*γ := by nlinarith
  have h₃ : 1-γ*γ ≤ 2*(1-γ) := by nlinarith [sq_nonneg (1-γ)]
  have hz := h₁.trans_le h₂
  have e := mul_le_mul (h₂.trans h₃) h₃ hz.le (by positivity)
  have k : 2*ε*((1-γ*boost γ ε)*(1-γ*γ)) < γ*(boost γ ε-γ) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity))
    unfold boost
    linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ ε*(1-γ)^2 by positivity),
      show 0 < ε*(1-γ)^2 by positivity]
  rw [div_sub_div _ _ h₁.ne' hz.ne',lt_div_iff₀ (mul_pos h₁ hz)]
  linarith only [k]

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

/-- An elementary upper bound on binary relative entropy. -/
theorem bits (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q)) ≤ (q-p)^2/(q*(1-q)) := by
  have ha := sub_pos.mpr hp'
  have hb := sub_pos.mpr hq'
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le)
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) ha.le)).trans_eq ?_
  field_simp
  ring

/-- The information from one changed row decays cubically in one minus the discount. -/
theorem bit_cost (hg : 1/2 ≤ γ) (hlt : γ < 1) (he : 0 < ε) (he' : ε < 1/64) :
    let q := boost γ ε
    γ*Real.log (γ/q) + (1-γ)*Real.log ((1-γ)/(1-q)) ≤ 4096*ε^2*(1-γ)^3 := by
  intro q
  obtain ⟨ha,hb,hc⟩ := boost_bounds hg hlt he he'
  have hp : 0 < γ := by linarith
  have hq : 0 < q := hp.trans ha
  have hd := sub_pos.mpr hlt
  have h : (1-γ)/4 ≤ q*(1-q) := by
    have e := mul_le_mul (hg.trans ha.le) hc (by positivity) hq.le
    unfold q
    linarith only [e]
  apply (bits hp hlt hq hb).trans
  rw [div_le_iff₀ (mul_pos hq (sub_pos.mpr hb))]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  unfold q boost
  exact le_of_eq (by ring)

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

/-- The next state is either the same state or state zero. -/
def toss (s : Fin (m+1)) (p : ℝ) : Measure (Fin (m+1)) :=
  ENNReal.ofReal p • Measure.dirac s + ENNReal.ofReal (1-p) • Measure.dirac 0

/-- A valid survival probability gives a probability law. -/
theorem toss_prob (s : Fin (m+1)) (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (toss s p) := by
  constructor
  simp only [toss,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
  simp

/-- A two-point update including the coincident outcomes at state zero. -/
theorem toss_mean (s : Fin (m+1)) (hp : p ∈ Set.Icc 0 1) (f : Fin (m+1) → ℝ) :
    (∫ y, f y ∂toss s p) = p*f s + (1-p)*f 0 := by
  unfold toss
  rw [integral_add_measure ((table_integrable f (Measure.dirac s)).smul_measure ENNReal.ofReal_ne_top)
    ((table_integrable f (Measure.dirac 0)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal hp.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  rfl

/-- Transition model indexed by a survival probability for each pair. -/
def world (u : Pair m a → Set.Icc (0:ℝ) 1) : Kernel (Pair m a) (Fin (m+1)) :=
  ⟨fun x => toss x.1 (u x).val,measurable_of_countable _⟩

instance (u : Pair m a → Set.Icc (0:ℝ) 1) : IsMarkovKernel (world u) := by
  constructor
  intro x
  exact toss_prob x.1 (u x).property

/-- Read the optimal Bellman equation and an attaining action for the survival model. -/
theorem world_step [NeZero a] (u : Pair m a → Set.Icc (0:ℝ) 1)
    (hg : 0 ≤ γ) (hlt : γ < 1) :
    let v := topV (world u) gain γ
    let Q := topQ (world u) gain γ
    v 0 = 0 ∧ (∀ x, Q x = gain x + γ * ((u x).val * v x.1)) ∧
    (∀ x, Q x ≤ v x.1) ∧ ∃ f : Fin (m+1) → Fin a, ∀ s, v s = Q (s,f s) := by
  have hr (x : Pair m a) : gain x ∈ Set.Icc 0 1 := by unfold gain; split <;> simp
  obtain ⟨v,q,f,c⟩ := candidate_exists (world u) hr hg hlt
  obtain ⟨hq,hv,_⟩ := c.identify hr hg hlt
  rw [hq,hv]
  have h (x : Pair m a) : q x = gain x + γ * ((u x).val*v x.1 + (1-(u x).val)*v 0) := by
    rw [← c.update]
    exact congrArg (fun y => gain x + γ*y) (toss_mean x.1 (u x).property v)
  have e := (c.best 0).symm.trans (h (0,f 0))
  simp [gain] at e
  have hz : v 0 = 0 := by
    apply (mul_eq_zero.mp (show (1-γ)*v 0 = 0 by linarith only [e])).resolve_left
    exact (sub_pos.mpr hlt).ne'
  exact ⟨hz,fun x => by simpa only [hz,mul_zero,add_zero] using h x,
    fun x => c.upper x.1 x.2, f,fun s => (c.best s).symm⟩

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

/-- Changing one live row separates the corresponding optimal table entries. -/
theorem gap [NeZero a] (x : Pair m a) (hx : x.1 ≠ 0)
    (u v : Pair m a → Set.Icc (0:ℝ) 1)
    (hu : ∀ y, (u y).val = γ) (hv : (v x).val = boost γ ε)
    (hg : 1/2 ≤ γ) (hlt : γ < 1) (he : 0 < ε) (he' : ε < 1/64) :
    2*ε < topQ (world v) gain γ x - topQ (world u) gain γ x := by
  have hp : 0 < γ := by linarith
  obtain ⟨ha,hb,_⟩ := boost_bounds hg hlt he he'
  obtain ⟨_,A,_,f,B⟩ := world_step u hp.le hlt
  obtain ⟨_,C,D,_⟩ := world_step v hp.le hlt
  have hq : topV (world u) gain γ x.1 = topQ (world u) gain γ x := by
    rw [B x.1,A,A]
    simp [hu,gain]
  have hr : gain x = 1 := if_neg hx
  have hbase : topQ (world u) gain γ x = 1/(1-γ*γ) := by
    have h := A x
    rw [hq,hu,hr] at h
    apply (eq_div_iff (show 0 < 1-γ*γ by nlinarith).ne').mpr
    linarith only [h]
  have halt : 1/(1-γ*boost γ ε) ≤ topQ (world v) gain γ x := by
    have h := C x
    rw [hv,hr] at h
    have hd : 0 < 1-γ*boost γ ε := by nlinarith
    apply (div_le_iff₀ hd).mpr
    linarith only [h, mul_le_mul_of_nonneg_left (D x) (mul_nonneg hp.le (hp.trans ha).le)]
  rw [hbase]
  exact (jump hg hlt he he').trans_le (sub_le_sub halt le_rfl)

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

open InformationTheory Finset

/-- Only the two distinct successor atoms contribute to relative entropy. -/
theorem toss_cost (s : Fin (m+1)) (hs : s ≠ 0) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    klDiv (toss s p) (toss s q) =
      ENNReal.ofReal (p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q))) := by
  letI := toss_prob s (show p ∈ Set.Icc 0 1 from ⟨hp.le,hp'.le⟩)
  letI := toss_prob s (show q ∈ Set.Icc 0 1 from ⟨hq.le,hq'.le⟩)
  have h₁ (r : ℝ) : toss s r {s} = ENNReal.ofReal r := by
    simp [toss, Ne.symm hs]
  have h₂ (r : ℝ) : toss s r {0} = ENNReal.ofReal (1-r) := by
    simp [toss, hs]
  have h₃ (r : ℝ) (i : Fin (m+1)) (hi : i ∉ ({s,0} : Finset _)) : toss s r {i} = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [toss, Ne.symm hi.1,Ne.symm hi.2]
  have ac : toss s p ≪ toss s q := by
    rw [absolutelyContinuous_iff_atom_support]
    intro i hi
    by_cases h : i ∈ ({s,0} : Finset _)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · rw [h₁] at hi
        exact False.elim ((ENNReal.ofReal_pos.mpr hq).ne' hi)
      · rw [h₂] at hi
        exact False.elim ((ENNReal.ofReal_pos.mpr (sub_pos.mpr hq')).ne' hi)
    · exact h₃ p i h
  refine (relativeEntropy_finite_sum_log _ _ ac).trans ?_
  rw [← sum_subset (subset_univ ({s,0} : Finset _)) (by
    intro i _ hi
    rw [h₃ p i hi,ENNReal.toReal_zero,zero_mul])]
  rw [sum_pair hs,h₁,h₁,h₂,h₂,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal (sub_pos.mpr hp').le,ENNReal.toReal_ofReal (sub_pos.mpr hq').le]

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

open InformationTheory

/-- A common randomized report cannot improve the information in a transcript. -/
theorem joint_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] (hd : 0 < δ) (A : Set (X × Y))
    (ha : MeasurableSet A)
    (p : (μ ⊗ₘ κ).real A ≤ δ) (q : (ν ⊗ₘ κ).real Aᶜ ≤ δ) :
    ENNReal.ofReal (Real.log ((1/8192)/δ)) ≤ klDiv μ ν := by
  by_cases htop : klDiv μ ν = ⊤
  · rw [htop]; exact le_top
  have h := (bretagnolleHuber (P := μ ⊗ₘ κ) (Q := ν ⊗ₘ κ) ha).trans (add_le_add p q)
  unfold bretagnolleHuberScale relativeEntropy at h
  rw [klDiv_compProd_left,if_neg htop] at h
  have hx : Real.exp (-(klDiv μ ν).toReal) ≤ 4*δ := by linarith only [h]
  have hy := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hy
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  apply le_trans _ (neg_le.mp hy)
  rw [← Real.log_inv]
  apply Real.log_le_log (by positivity)
  field_simp
  norm_num

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

variable (alg : Thompson.HistoryAlgorithm (Arm m a) (Fin (m+1)))
    (report : Kernel (Trace m a t) (Pair m a → ℝ)) [IsMarkovKernel report]

/-- Disjoint accuracy events give a binary test on the reported table. -/
theorem compare_laws (hd : 0 < δ) (ha : accurate γ ε δ alg report)
    (P H : Kernel (Pair m a) (Fin (m+1))) [IsMarkovKernel P] [IsMarkovKernel H]
    (x : Pair m a) (hx : 2*ε < topQ H gain γ x - topQ P gain γ x) :
    ENNReal.ofReal (Real.log ((1/8192)/δ)) ≤ InformationTheory.klDiv
      (canonicalBanditHistoryMeasure alg (oracle P) t)
      (canonicalBanditHistoryMeasure alg (oracle H) t) := by
  let event (q : Pair m a → ℝ) : Set (Trace m a t × (Pair m a → ℝ)) :=
    {z | ‖z.2 - q‖ ≤ ε}
  have hm (q : Pair m a → ℝ) : MeasurableSet (event q) :=
    measurableSet_le (measurable_snd.sub measurable_const).norm measurable_const
  have bad (W : Kernel (Pair m a) (Fin (m+1))) [IsMarkovKernel W] :
      (canonicalBanditHistoryMeasure alg (oracle W) t ⊗ₘ report).real
        (event (topQ W gain γ))ᶜ ≤ δ := by
    have h := probReal_add_probReal_compl
      (μ := canonicalBanditHistoryMeasure alg (oracle W) t ⊗ₘ report) (hm (topQ W gain γ))
    have hw : 1-δ ≤ (canonicalBanditHistoryMeasure alg (oracle W) t ⊗ₘ report).real
        (event (topQ W gain γ)) := ha W
    linarith only [h,hw]
  refine joint_test _ _ report hd _ (hm (topQ H gain γ)) ?_ (bad H)
  apply le_trans _ (bad P)
  refine measureReal_mono ?_
  intro z hz h
  have hh := (norm_le_pi_norm (z.2 - topQ H gain γ) x).trans hz
  have hp := (norm_le_pi_norm (z.2 - topQ P gain γ) x).trans h
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hh hp
  linarith only [hh.1,hp.2,hx]

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

variable (alg : Thompson.HistoryAlgorithm (Arm m a) (Fin (m+1)))
    (report : Kernel (Trace m a t) (Pair m a → ℝ)) [IsMarkovKernel report]

open InformationTheory Finset

/-- Adaptive history divergence is bounded by expected queries at the sole changed pair times their cost. -/
theorem local_history (x : Pair m a) (hx : x.1 ≠ 0)
    (u v : Pair m a → Set.Icc (0:ℝ) 1)
    (hu : (u x).val = γ) (hv : (v x).val = boost γ ε)
    (same : ∀ y, y ≠ x → u y = v y)
    (hg : 1/2 ≤ γ) (hlt : γ < 1) (he : 0 < ε) (he' : ε < 1/64) (t : ℕ) :
    klDiv (canonicalBanditHistoryMeasure alg (oracle (world u)) t)
      (canonicalBanditHistoryMeasure alg (oracle (world v)) t) ≤
    canonicalRealizedExpectedPullCountThrough alg (oracle (world u)) t (finProdFinEquiv x) *
      ENNReal.ofReal (4096*ε^2*(1-γ)^3) := by
  rw [banditHistoryRelativeEntropy_eq_expectedPulls_sum, sum_eq_single (finProdFinEquiv x)]
  · refine mul_le_mul_right ?_ _
    change klDiv (toss (finProdFinEquiv.symm (finProdFinEquiv x)).1 (u (finProdFinEquiv.symm (finProdFinEquiv x))).val)
      (toss (finProdFinEquiv.symm (finProdFinEquiv x)).1 (v (finProdFinEquiv.symm (finProdFinEquiv x))).val) ≤ _
    have hp : 0 < γ := by linarith
    obtain ⟨ha,hb,_⟩ := boost_bounds hg hlt he he'
    rw [Equiv.symm_apply_apply,hu,hv,toss_cost x.1 hx hp hlt (hp.trans ha) hb]
    exact ENNReal.ofReal_le_ofReal (bit_cost hg hlt he he')
  · intro i _ hi
    have h : finProdFinEquiv.symm i ≠ x := fun h => hi (by rw [← h,Equiv.apply_symm_apply])
    have e : oracle (world u) i = oracle (world v) i :=
      congrArg (fun z : Set.Icc (0:ℝ) 1 => toss (finProdFinEquiv.symm i).1 z.val) (same _ h)
    rw [e,klDiv_self,mul_zero]
  · simp

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

open Finset

/-- Embed the live rows in the query set. -/
def index (y : Fin m × Fin a) : Arm m a := finProdFinEquiv (y.1.succ,y.2)

/-- Sum the per-row information demands and bound them by the entire query budget. -/
theorem account (c : Arm m a → ℝ≥0∞) (L D : ℝ)
    (hs : ∑ i, c i = (t:ℝ≥0∞)+1) (hl : 0 ≤ L) (hd : 0 ≤ D)
    (h : ∀ y, ENNReal.ofReal L ≤ c (index y) * ENNReal.ofReal D) :
    (m:ℝ)*a*L ≤ ((t:ℝ)+1)*D := by
  have hinj : Function.Injective (@index m a) := by
    rintro ⟨s,i⟩ ⟨r,j⟩ e
    have z := finProdFinEquiv.injective e
    simpa using z
  have hsub : ∑ y, c (index y) ≤ (t:ℝ≥0∞)+1 := by
    rw [← hs,← sum_image hinj.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  have v := sum_le_sum (s := univ) (fun y _ => h y)
  rw [← sum_mul, sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul] at v
  have u := v.trans (mul_le_mul_left hsub _)
  have w := ENNReal.toReal_mono (by finiteness) u
  simpa [ENNReal.toReal_mul,ENNReal.toReal_add,ENNReal.toReal_ofReal hl,ENNReal.toReal_ofReal hd] using w

end

section

variable {m a t : ℕ} {γ ε δ p q : ℝ}

/-- Pay a factor of two to count the absorbing state in the size of the state space. -/
theorem normalize (hm : 0 < m) (hlt : γ < 1) (he : 0 < ε) {L : ℝ} (hl : 0 ≤ L)
    (h : (m:ℝ)*a*L ≤ ((t:ℝ)+1)*(4096*ε^2*(1-γ)^3)) :
    (1/8192:ℝ) * (m+1) * a / (1-γ)^3 * (L / ε^2) ≤ (t:ℝ)+1 := by
  have hd := sub_pos.mpr hlt
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (a:ℝ)*L by positivity)
  field_simp
  linarith only [h,h2]

end

/-- Theorem 2.7 for fixed positive budgets, at least two states and discounts at least one half. -/
theorem query_lower :
  ∀ (m a t : ℕ), 0 < m → 0 < a →
  ∀ γ ε δ : ℝ, 1/2 ≤ γ → γ < 1 → 0 < ε → ε < 1/64 → 0 < δ → δ < 1/8192 →
  ∀ (alg : Thompson.HistoryAlgorithm (Arm m a) (Fin (m+1)))
    (report : Kernel (Trace m a t) (Pair m a → ℝ)) [IsMarkovKernel report],
    accurate γ ε δ alg report →
    (1/8192:ℝ) * (m+1) * a / (1-γ)^3 * (Real.log ((1/8192)/δ) / ε^2) ≤ (t:ℝ)+1 := by
  intro m a t hm ha γ ε δ hg hlt he he' hd hd' alg report _ good
  haveI : NeZero a := ⟨ha.ne'⟩
  have hp : 0 < γ := by linarith
  have hL := Real.log_nonneg ((one_le_div hd).mpr hd'.le)
  have hD := sub_pos.mpr hlt
  obtain ⟨hb,hb',_⟩ := boost_bounds hg hlt he he'
  let u : Pair m a → Set.Icc (0:ℝ) 1 := fun _ => ⟨γ,hp.le,hlt.le⟩
  apply normalize hm hlt he hL
  apply account _ _ _ (sum_canonicalRealizedExpectedPullCountThrough_general alg
    (oracle (world u)) t) hL (by positivity)
  intro y
  let x : Pair m a := (y.1.succ,y.2)
  have hx : x.1 ≠ 0 := Fin.succ_ne_zero _
  let v : Pair m a → Set.Icc (0:ℝ) 1 :=
    fun z => if z = x then ⟨boost γ ε, (hp.trans hb).le,hb'.le⟩ else u z
  have hv : (v x).val = boost γ ε := by simp [v]
  have eq : ∀ z, z ≠ x → u z = v z := fun z hz => (if_neg hz).symm
  have hj := gap x hx u v (fun _ => rfl) hv hg hlt he he'
  exact (compare_laws alg report hd good _ _ x hj).trans
    (local_history alg x hx u v rfl hv eq hg hlt he he' t)

end Query
end BanditRLProof.DiscountedRL
