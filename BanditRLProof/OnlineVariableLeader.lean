import BanditRLProof.OnlineLeaderStep
import BanditRLProof.OnlineAdaptiveEnergy

/-!
Orabona v10, Corollary 7.6 (printed p. 102).
Positive learning rates need not decrease when retaining the signed correction.
Only actual plays are inputs. Construct the auxiliary terminal decision inside
the argument. The square-root bound uses Lipschitz values on the feasible set.
-/

open Set BanditRL.OnlineConvex Finset
noncomputable section
namespace BanditRL.OnlineLearning.Leader

/-- A real, closed, strongly convex penalty on a nonempty closed convex carrier. -/
def penaltyLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ : E → ℝ) (μ : ℝ) : Prop :=
  V.Nonempty ∧ IsClosed V ∧ 0 < μ ∧ StrongConvexOn V μ ψ ∧
    ∀ r : ℝ, IsClosed {z | z ∈ V ∧ ψ z ≤ r}

/-- Every actual loss is finite and admits a relative supporting functional at each feasible point. -/
def supportedLosses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ℓ : ℕ → E → EReal) (T : ℕ) : Prop :=
  ∀ i < T, ∀ x ∈ V, ((ℓ i x).toReal : EReal) = ℓ i x ∧
    ∃ g : E →L[ℝ] ℝ, ∀ z ∈ V, (ℓ i x).toReal + g (z-x) ≤ (ℓ i z).toReal

/-- Use the last actual learning rate also for the auxiliary terminal minimization. -/
def scaledPenalty {E : Type*} (ψ : E → ℝ) (m : ℝ) (η : ℕ → ℝ) (T i : ℕ) (z : E) : ℝ :=
  (ψ z - m) / η (min i (T-1))

/-- Zero-based square-root schedule fixed before observing the next loss. -/
def rootRate (α μ L : ℝ) (i : ℕ) : ℝ :=
  α * Real.sqrt μ / (L * Real.sqrt ((i:ℝ)+1))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

omit [NormedSpace ℝ E] in
/-- For a closed carrier, closed restricted sublevels are equivalent to relative lower semicontinuity. -/
theorem cuts_iff (hc : IsClosed V) :
    (∀ r : ℝ, IsClosed {z | z ∈ V ∧ f z ≤ r}) ↔ LowerSemicontinuousOn f V := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  constructor
  · intro h r
    refine ⟨{z | z ∈ V ∧ f z ≤ r},h r,?_⟩
    ext z
    simp
  · intro h r
    obtain ⟨W,hW,he⟩ := h r
    change IsClosed (V ∩ f ⁻¹' Iic r)
    rw [he]
    exact hc.inter hW

/-- A minimum on the unit ball bounds the radius of any improvement, without a support oracle. -/
theorem radial_bound (hm : 0 < μ) (hs : StrongConvexOn V μ f)
    (hp : p ∈ V) (hx : IsMinOn f (V ∩ Metric.closedBall p 1) x)
    (hz : z ∈ V) (hle : f z ≤ f p) :
    ‖z-p‖ ≤ 1 + 2*(f p - f x)/μ := by
  have he : f x ≤ f p := hx (show p ∈ V ∩ Metric.closedBall p 1 from ⟨hp,by simp⟩)
  by_cases h : ‖z-p‖ ≤ 1
  · exact h.trans (le_add_of_nonneg_right (div_nonneg (by linarith) hm.le))
  have hd : 0 < ‖z-p‖ := by linarith
  let a := 1 / ‖z-p‖
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ 1-a := by
    unfold a
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hd]
    linarith
  have hy : a • z + (1-a) • p ∈ V ∩ Metric.closedBall p 1 := by
    refine ⟨hs.1 hz hp ha.le hb (by ring),?_⟩
    rw [Metric.mem_closedBall,dist_eq_norm,show a • z + (1-a) • p - p = a • (z-p) by module,
      norm_smul,Real.norm_of_nonneg ha.le]
    exact le_of_eq (one_div_mul_cancel hd.ne')
  have hi := le_trans (hx hy) (hs.2 hz hp ha.le hb (by ring))
  simp only [smul_eq_mul] at hi
  have eq : a * (1-a) * (μ / 2 * ‖z-p‖^2) = μ / 2 * (‖z-p‖-1) := by
    unfold a
    field_simp
  rw [eq] at hi
  rw [← sub_le_iff_le_add',le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left hle ha.le]

/-- Closed strong convexity gives a unique minimum even without a supplied support. -/
theorem closed_minimum :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : E → ℝ) (μ : ℝ),
    penaltyLaw V ψ μ → ∃! p, p ∈ V ∧ IsMinOn ψ V p := by
  intro E _ _ _ V ψ μ h
  obtain ⟨⟨p,hp⟩,hv,hm,hs,hc⟩ := h
  letI := FiniteDimensional.proper ℝ E
  have hl := (cuts_iff hv).mp hc
  obtain ⟨x,_,hx⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show (V ∩ Metric.closedBall p 1).Nonempty from ⟨p,hp,by simp⟩)
    ((isCompact_closedBall p 1).inter_left hv) (hl.mono inter_subset_left)
  let K := {z | z ∈ V ∧ ψ z ≤ ψ p}
  have hK : IsCompact K := by
    apply (isCompact_closedBall p (1 + 2*(ψ p - ψ x)/μ)).of_isClosed_subset (hc _)
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact radial_bound hm hs hp hx hz.1 hz.2
  obtain ⟨y,hy,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show K.Nonempty from ⟨p,hp,le_rfl⟩) hK (hl.mono (fun _ h => h.1))
  have hglobal : IsMinOn ψ V y := by
    intro z hz
    rcases le_total (ψ z) (ψ p) with h | h
    · exact hmin (show z ∈ K from ⟨hz,h⟩)
    · exact hy.2.trans h
  exact ⟨y,⟨hy.1,hglobal⟩,fun _ h =>
    (hs.strictConvexOn hm).eq_of_isMinOn h.2 hglobal h.1 hy.1⟩
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

/-- A support at each feasible point gives both convexity and relative lower semicontinuity. -/
theorem supported_regular (hv : Convex ℝ V)
    (hs : ∀ x ∈ V, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ V, f x + g (z-x) ≤ f z) :
    ConvexOn ℝ V f ∧ LowerSemicontinuousOn f V := by
  refine ⟨⟨hv,?_⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    let p := a • x + b • y
    obtain ⟨g,hg⟩ := hs p (hv hx hy ha hb hab)
    have h1 := mul_le_mul_of_nonneg_left (hg x hx) ha
    have h2 := mul_le_mul_of_nonneg_left (hg y hy) hb
    have hg0 : a * g (x-p) + b * g (y-p) = 0 := by
      have he : a • (x-p) + b • (y-p) = 0 := by
        rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
        exact sub_self _
      simpa only [map_add,map_smul,smul_eq_mul,map_zero] using congrArg g he
    change f p ≤ a * f x + b * f y
    nlinarith [congrArg (fun t => t * f p) hab]
  · intro x hx r hr
    obtain ⟨g,hg⟩ := hs x hx
    have hc : Continuous (fun z => f x + g (z-x)) := by fun_prop
    have h : LowerSemicontinuousWithinAt (fun z => f x + g (z-x)) V x :=
      hc.continuousWithinAt.lowerSemicontinuousWithinAt
    filter_upwards [h r (by simpa using hr),self_mem_nhdsWithin] with z hz hv
    exact lt_of_lt_of_le hz (hg z hv)

/-- Add a convex lower semicontinuous term without losing the strong convexity parameter. -/
theorem penalty_add (hf : penaltyLaw V f μ) (hc : ConvexOn ℝ V ψ)
    (hl : LowerSemicontinuousOn ψ V) : penaltyLaw V (fun z => f z + ψ z) μ := by
  obtain ⟨hn,hv,hm,hs,hd⟩ := hf
  refine ⟨hn,hv,hm,⟨hs.1,?_⟩,(cuts_iff hv).mpr (((cuts_iff hv).mp hd).add hl)⟩
  intro x hx y hy a b ha hb hab
  have h1 := hs.2 hx hy ha hb hab
  have h2 := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

/-- Center by any constant and divide by a positive learning rate. -/
theorem penalty_scale (h : penaltyLaw V ψ μ) (m : ℝ) {a : ℝ} (ha : 0 < a) :
    penaltyLaw V (fun z => (ψ z - m) / a) (μ/a) := by
  obtain ⟨hn,hv,hm,hs,hc⟩ := h
  refine ⟨hn,hv,div_pos hm ha,⟨hs.1,?_⟩,?_⟩
  · intro x hx y hy u v hu hv' huv
    have h := hs.2 hx hy hu hv' huv
    simp only [smul_eq_mul] at h ⊢
    rw [div_le_iff₀ ha]
    calc
      _ ≤ u * ψ x + v * ψ y - u*v*(μ/2*‖x-y‖^2) - m := by linarith
      _ = _ := by
        field_simp
        nlinarith [congrArg (fun t => t*m) huv]
  · intro r
    have he : {z | z ∈ V ∧ (ψ z - m) / a ≤ r} = {z | z ∈ V ∧ ψ z ≤ r*a + m} := by
      ext z
      simp only [mem_setOf_eq,div_le_iff₀ ha,sub_le_iff_le_add]
    rw [he]
    exact hc _
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

/-- Any prefix of supported losses preserves the regularity of the scaled penalty. -/
theorem prefix_law (hf : penaltyLaw V f μ) (hℓ : supportedLosses V ℓ T) (hi : i ≤ T) :
    penaltyLaw V (fun z => f z + ∑ j ∈ range i, (ℓ j z).toReal) μ := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    have hc := supported_regular (f := fun z => (ℓ i z).toReal) hf.2.2.2.1.1
      (fun x hx => (hℓ i hi x hx).2)
    simpa only [sum_range_succ,add_assoc] using penalty_add (ih (by omega)) hc.1 hc.2

/-- Outside the feasible set no finiteness condition is needed for this identity. -/
theorem obj_on_set (φ : ℕ → E → ℝ) (hℓ : supportedLosses V ℓ T) (hi : i ≤ T)
    (hz : z ∈ V) :
    obj φ ℓ i z = ((φ i z + ∑ j ∈ range i, (ℓ j z).toReal : ℝ) : EReal) := by
  rw [obj,EReal.coe_add,sum_cast]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact (hℓ j (lt_of_lt_of_le (mem_range.mp hj) hi) z hz).1.symm

/-- Feasible choices are unchanged by replacing each extended loss with its real restriction. -/
theorem choices_iff_min (φ : ℕ → E → ℝ) (hℓ : supportedLosses V ℓ T) (hi : i ≤ T) :
    x ∈ choices V φ ℓ i ↔ x ∈ V ∧
      IsMinOn (fun z => φ i z + ∑ j ∈ range i, (ℓ j z).toReal) V x := by
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro z hz
    have h := hx.2 z hz
    rw [obj_on_set φ hℓ hi hx.1,obj_on_set φ hℓ hi hz,EReal.coe_le_coe_iff] at h
    exact h
  · intro hx
    refine ⟨hx.1,?_⟩
    intro z hz
    rw [obj_on_set φ hℓ hi hx.1,obj_on_set φ hℓ hi hz,EReal.coe_le_coe_iff]
    exact hx.2 hz

/-- All decisions including the auxiliary terminal choice exist and are unique. -/
theorem choices_available :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : E → ℝ) (μ : ℝ) (ℓ : ℕ → E → EReal) (T : ℕ)
    (η : ℕ → ℝ) (m : ℝ),
    penaltyLaw V ψ μ → supportedLosses V ℓ T → 0 < T → (∀ i < T, 0 < η i) →
    (∃ x, play V (scaledPenalty ψ m η T) ℓ x (T+1)) ∧
    ∀ i ≤ T, ∃! z, z ∈ choices V (scaledPenalty ψ m η T) ℓ i := by
  intro E _ _ _ V ψ μ ℓ T η m h hℓ hT hη
  let φ := scaledPenalty ψ m η T
  have he (i) (hi : i ≤ T) : ∃! z, z ∈ choices V φ ℓ i := by
    have hr := penalty_scale h m (hη (min i (T-1)) (by omega))
    have hc := closed_minimum _ _ _ (prefix_law hr hℓ hi)
    simp only [choices_iff_min φ hℓ hi]
    exact hc
  refine ⟨(decisions V φ φ ℓ (T+1) h.1).1.mpr ?_,he⟩
  intro i hi
  exact (he i (by omega)).exists
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

/-- On the feasible set, the original plays also minimize the real restrictions cast back to EReal. -/
theorem play_restrict {φ : ℕ → E → ℝ} {y : ℕ → E}
    (hℓ : supportedLosses V ℓ T) (hy : play V φ ℓ y (T+1)) :
    play V φ (fun i z => ((ℓ i z).toReal : EReal)) y (T+1) := by
  intro i hi
  have hc := (choices_iff_min φ hℓ (show i ≤ T by omega)).mp (hy i hi)
  refine ⟨hc.1,?_⟩
  intro z hz
  have h : φ i (y i) + ∑ j ∈ range i, (ℓ j (y i)).toReal ≤
      φ i z + ∑ j ∈ range i, (ℓ j z).toReal := hc.2 hz
  simpa only [obj,← sum_cast,← EReal.coe_add,EReal.coe_le_coe_iff] using h

/-- Extend actual play by one terminal choice, then charge the change of penalty only before it. -/
theorem aggregate [FiniteDimensional ℝ E] {x : ℕ → E} {u : E}
    (h : penaltyLaw V ψ μ) (hℓ : supportedLosses V ℓ T) (hT : 0 < T)
    (hη : ∀ i < T, 0 < η i) (hp : IsMinOn ψ V p)
    (hx : play V (scaledPenalty ψ (ψ p) η T) ℓ x T) (hu : u ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < T, ∀ z ∈ V, let φ := scaledPenalty ψ (ψ p) η T
      (obj φ ℓ i (x i)).toReal - (obj φ ℓ (i+1) z).toReal + (ℓ i (x i)).toReal ≤
        c i + (φ i z - φ (i+1) z)) :
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      (ψ u - ψ p) / η (T-1) + (∑ i ∈ range T, c i) +
        ∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p) := by
  let φ := scaledPenalty ψ (ψ p) η T
  let F := fun i z => φ i z + ∑ j ∈ range i, (ℓ j z).toReal
  obtain ⟨y,hy⟩ := (choices_available V ψ μ ℓ T η (ψ p) h hℓ hT hη).1
  have he (i) (hi : i < T) : y i = x i :=
    ((choices_available V ψ μ ℓ T η (ψ p) h hℓ hT hη).2 i hi.le).unique
      (hy i (by omega)) (hx i hi)
  have hv (i) (hi : i ≤ T) : y i ∈ V := (hy i (by omega)).1
  have ht : F T (y T) ≤ F T u :=
    ((choices_iff_min φ hℓ le_rfl).mp (hy T (by omega))).2 hu
  have h0 : 0 ≤ φ 0 (y 0) := div_nonneg (sub_nonneg.mpr (hp (hv 0 (by omega))))
    (hη _ (by omega)).le
  have hsum : (∑ i ∈ range T, (F i (y i) - F (i+1) (y (i+1)) + (ℓ i (x i)).toReal)) ≤
      ∑ i ∈ range T, (c i + (φ i (y (i+1)) - φ (i+1) (y (i+1)))) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hz := hv (i+1) hi'
    have ht' := hs i hi' (y (i+1)) hz
    change (obj φ ℓ i (x i)).toReal - (obj φ ℓ (i+1) (y (i+1))).toReal + _ ≤ _ at ht'
    rw [obj_on_set φ hℓ hi'.le (hx i hi').1,obj_on_set φ hℓ hi' hz,
      EReal.toReal_coe,EReal.toReal_coe] at ht'
    rw [he i hi']
    exact ht'
  have hd : (∑ i ∈ range T, (φ i (y (i+1)) - φ (i+1) (y (i+1)))) =
      ∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p) := by
    conv => lhs; arg 1; rw [show T = T-1+1 by omega]
    rw [sum_range_succ]
    have hlast : φ (T-1) = φ (T-1+1) := by
      funext z
      simp only [φ,scaledPenalty,min_self,min_eq_right (show T-1 ≤ T-1+1 by omega)]
    rw [hlast,sub_self,add_zero]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [he (i+1) (by omega)]
    simp only [φ,scaledPenalty,min_eq_left hi'.le,min_eq_left (show i+1 ≤ T-1 by omega)]
    ring
  conv at hsum => rhs; rw [sum_add_distrib,hd]
  have heq : φ T u = (ψ u - ψ p) / η (T-1) := by
    simp only [φ,scaledPenalty,min_eq_right (show T-1 ≤ T by omega)]
  rw [real_balance (fun i z => (ℓ i z).toReal) (play_restrict hℓ hy) x u]
  change φ T u - φ 0 (y 0) + (∑ i ∈ range T,
    (F i (y i) - F (i+1) (y (i+1)) + (ℓ i (x i)).toReal)) + F T (y T) - F T u ≤ _
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

/-- Before the last actual decision the scale uses the rate of the current zero-based round. -/
theorem scaled_law (h : penaltyLaw V ψ μ) (hi : i < T) (hη : 0 < η i) (m : ℝ) :
    penaltyLaw V (scaledPenalty ψ m η T i) (μ/η i) := by
  unfold scaledPenalty
  rw [min_eq_left (show i ≤ T-1 by omega)]
  exact penalty_scale h m hη

/-- Adding the current loss preserves the curvature of the current scaled penalty. -/
theorem added_law (h : penaltyLaw V ψ μ) (hℓ : supportedLosses V ℓ T)
    (hi : i < T) (hη : 0 < η i) (m : ℝ) :
    let φ := scaledPenalty ψ m η T
    let F := fun z => obj φ ℓ i z + ℓ i z
    (∀ z ∈ V, ((F z).toReal : EReal) = F z) ∧
      StrongConvexOn V (μ/η i) (fun z => (F z).toReal) := by
  intro φ F
  let f := fun z => φ i z + ∑ j ∈ range (i+1), (ℓ j z).toReal
  have hs : StrongConvexOn V (μ/η i) f :=
    (prefix_law (scaled_law h hi hη m) hℓ (show i+1 ≤ T from hi)).2.2.2.1
  have he (z) (hz : z ∈ V) : (f z : EReal) = F z := by
    dsimp only [f,F]
    rw [obj_on_set φ hℓ hi.le hz,sum_range_succ,← add_assoc,EReal.coe_add,(hℓ i hi z hz).1]
  refine ⟨?_,⟨hs.1,?_⟩⟩
  · intro z hz
    rw [← he z hz,EReal.toReal_coe]
  · intro x hx y hy a b ha hb hab
    simp only [← he _ (hs.1 hx hy ha hb hab),← he x hx,← he y hy,EReal.toReal_coe]
    exact hs.2 hx hy ha hb hab

/-- Variable-rate FTRL with the signed correction, including increases in the learning rate. -/
theorem variable_regret :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : E → ℝ) (μ : ℝ) (ℓ : ℕ → E → EReal) (T : ℕ)
    (η : ℕ → ℝ) (p : E) (x : ℕ → E) (u : E) (g : ℕ → E →L[ℝ] ℝ),
    penaltyLaw V ψ μ → supportedLosses V ℓ T → 0 < T → (∀ i < T, 0 < η i) →
    p ∈ V → IsMinOn ψ V p → play V (scaledPenalty ψ (ψ p) η T) ℓ x T → u ∈ V →
    (∀ i < T, ∀ z ∈ V, (ℓ i (x i)).toReal + g i (z-x i) ≤ (ℓ i z).toReal) →
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      (ψ u - ψ p) / η (T-1) + (∑ i ∈ range T, η i / (2*μ) * ‖g i‖^2) +
        ∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p) := by
  intro E _ _ _ V ψ μ ℓ T η p x u g h hℓ hT hη _ hp hx hu hg
  let φ := scaledPenalty ψ (ψ p) η T
  apply aggregate h hℓ hT hη hp hx hu (fun i => η i / (2*μ) * ‖g i‖^2)
  intro i hi z hz
  have hgi (y) (hy : y ∈ V) : ℓ i (x i) + (g i (y-x i) : EReal) ≤ ℓ i y := by
    rw [← (hℓ i hi (x i) (hx i hi).1).1,← (hℓ i hi y hy).1,← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hg i hi y hy
  obtain ⟨hf,hc⟩ := added_law h hℓ hi (hη i hi) (ψ p)
  have hm := h.2.2.1
  have ha := hη i hi
  have hb := ordinary_step V φ ℓ i (μ/η i) (x i) z (g i) (hx i hi) hz (div_pos hm ha) hf hc hgi
  have he : ‖g i‖^2 / (2 * (μ / η i)) = η i / (2*μ) * ‖g i‖^2 := by
    field_simp
  have hl := hb.1.trans hb.2
  rw [he] at hl
  exact hl
end

section
variable {α μ L : ℝ} {T : ℕ}

/-- The square-root learning rate is positive and nonincreasing. -/
theorem rate_order (ha : 0 < α) (hm : 0 < μ) (hL : 0 < L) (i : ℕ) :
    0 < rootRate α μ L i ∧ rootRate α μ L (i+1) ≤ rootRate α μ L i := by
  unfold rootRate
  refine ⟨by positivity,div_le_div_of_nonneg_left (by positivity) (by positivity) ?_⟩
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply Real.sqrt_le_sqrt
  push_cast
  linarith

/-- Bound the accumulated costs by the existing prefix-energy estimate at unit increments. -/
theorem rate_total (ha : 0 < α) (hm : 0 < μ) (hL : 0 < L) (T : ℕ) :
    (∑ i ∈ range T, rootRate α μ L i / (2*μ) * L^2) ≤
      α * L * Real.sqrt T / Real.sqrt μ := by
  have hs : (∑ i ∈ range T, 1 / Real.sqrt ((i:ℝ)+1)) ≤ 2 * Real.sqrt T := by
    simpa using BanditRL.OnlineAdaptiveEnergy.sum_div_sqrt_prefix (fun _ => 1) T
      (fun _ _ => zero_le_one)
  have hr := Real.sqrt_pos.mpr hm
  calc
    _ = α * L / (2 * Real.sqrt μ) * (∑ i ∈ range T, 1 / Real.sqrt ((i:ℝ)+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold rootRate
      have hi : 0 < Real.sqrt ((i:ℝ)+1) := by positivity
      field_simp
      rw [Real.sq_sqrt hm.le]
    _ ≤ α * L / (2 * Real.sqrt μ) * (2 * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- The final penalty is scaled at the last actual round. -/
theorem rate_last (ha : 0 < α) (hm : 0 < μ) (hL : 0 < L) (hT : 0 < T) (A : ℝ) :
    A / rootRate α μ L (T-1) = (A/α) * L * Real.sqrt T / Real.sqrt μ := by
  unfold rootRate
  rw [Nat.cast_sub (show 1 ≤ T from hT),Nat.cast_one,sub_add_cancel]
  have ht : 0 < Real.sqrt T := by positivity
  have hr := Real.sqrt_pos.mpr hm
  field_simp
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ f : E → ℝ} {μ m : ℝ} {T i : ℕ} {η : ℕ → ℝ}
    {ℓ : ℕ → E → EReal} {p x z : E}

/-- Use variation of loss values on V directly. A relative boundary support need not be bounded. -/
theorem lipschitz_cost {L : ℝ} (h : penaltyLaw V ψ μ) (hℓ : supportedLosses V ℓ T)
    (hi : i < T) (hη : 0 < η i) (m : ℝ)
    (hx : x ∈ choices V (scaledPenalty ψ m η T) ℓ i) (hz : z ∈ V)
    (hl : |(ℓ i x).toReal - (ℓ i z).toReal| ≤ L * ‖x-z‖) :
    let φ := scaledPenalty ψ m η T
    (obj φ ℓ i x).toReal - (obj φ ℓ (i+1) z).toReal + (ℓ i x).toReal ≤
      η i / (2*μ) * L^2 + (φ i z - φ (i+1) z) := by
  intro φ
  let f := fun z => φ i z + ∑ j ∈ range i, (ℓ j z).toReal
  have hc : StrongConvexOn V (μ/η i) f :=
    (prefix_law (scaled_law h hi hη m) hℓ hi.le).2.2.2.1
  have hm := h.2.2.1
  have hmin : IsMinOn f V x := ((choices_iff_min φ hℓ hi.le).mp hx).2
  have hs (y) (hy : y ∈ V) : f x + (0 : E →L[ℝ] ℝ) (y-x) ≤ f y := by
    simpa using (show f x ≤ f y from hmin hy)
  have hg := support_improvement (div_pos hm hη) hc hx.1 hz 0 hs
  simp only [ContinuousLinearMap.zero_apply,zero_sub] at hg
  have hq : L*‖x-z‖ - μ/η i/2*‖x-z‖^2 ≤ η i / (2*μ) * L^2 := by
    field_simp
    nlinarith [sq_nonneg (μ*‖x-z‖ - η i*L)]
  have hf := (added_law h hℓ hi hη m).1 z hz
  rw [update_real hf,obj_on_set φ hℓ hi.le hx.1,obj_on_set φ hℓ hi.le hz,
    EReal.toReal_coe,EReal.toReal_coe]
  change f x - (f z + _ + _) + _ ≤ _
  linarith [(le_abs_self _).trans hl]
end

section
/-- The correction is nonpositive for decreasing rates. Bound losses on V without an open enlargement. -/
theorem root_regret :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : E → ℝ) (μ : ℝ) (ℓ : ℕ → E → EReal) (T : ℕ)
    (α L : ℝ) (p : E) (x : ℕ → E) (u : E),
    penaltyLaw V ψ μ → supportedLosses V ℓ T → 0 < T → 0 < α → 0 < L →
    p ∈ V → IsMinOn ψ V p → play V (scaledPenalty ψ (ψ p) (rootRate α μ L) T) ℓ x T →
    u ∈ V → (∀ i < T, ∀ y ∈ V, ∀ z ∈ V, |(ℓ i y).toReal - (ℓ i z).toReal| ≤ L*‖y-z‖) →
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      ((ψ u - ψ p) / α + α) * L * Real.sqrt T / Real.sqrt μ := by
  intro E _ _ _ V ψ μ ℓ T α L p x u h hℓ hT ha hL _ hp hx hu hl
  let η := rootRate α μ L
  have hm := h.2.2.1
  have hη (i) (_ : i < T) : 0 < η i := (rate_order ha hm hL i).1
  have hc : (∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have hi' := mem_range.mp hi
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact sub_nonpos.mpr (one_div_le_one_div_of_le (hη (i+1) (by omega))
        (rate_order ha hm hL i).2)
    · exact sub_nonneg.mpr (hp (hx (i+1) (by omega)).1)
  have hs := aggregate h hℓ hT hη hp hx hu (fun i => η i / (2*μ) * L^2)
    (fun i hi z hz => lipschitz_cost h hℓ hi (hη i hi) (ψ p) (hx i hi) hz
      (hl i hi _ (hx i hi).1 z hz))
  refine hs.trans (le_trans (add_le_of_nonpos_right hc) ?_)
  refine (add_le_add le_rfl (rate_total ha hm hL T)).trans ?_
  rw [show η = rootRate α μ L from rfl,rate_last ha hm hL hT]
  exact le_of_eq (by ring)
end

end BanditRL.OnlineLearning.Leader
