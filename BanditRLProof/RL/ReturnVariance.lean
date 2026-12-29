import BanditRLProof.RL.PlanningBackup

/-!
Agarwal et al., June 27, 2026, p. 29. Lemma 2.11 with its deterministic scope and a separate randomized correction.
-/

open Matrix MeasureTheory ProbabilityTheory Preorder
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (r : S × A → ℝ) (γ : ℝ)

/-- Variance of the entire discounted trajectory from a forced initial pair. -/
def returnVariance (x : S × A) :=
  ∫ ω, (pathReturn r γ ω - actionValue P π r γ x)^2 ∂paths (transition P π) (Measure.dirac x)

def rowVariance (v : S → ℝ) (x : S × A) :=
  (∫ s, (v s)^2 ∂P x) - (∫ s, v s ∂P x)^2

/-- Variation of the action value under the next action law at a given state. -/
def selectionVariance (s : S) :=
  ∫ a, (actionValue P π r γ (s,a) - stateValue P π r γ s)^2 ∂π s

/-- The two terms printed in Equation (2.1), before accounting for action selection. -/
def varianceRhs (x : S × A) :=
  γ^2 * rowVariance P (stateValue P π r γ) x +
  γ^2 * ∫ y, returnVariance P π r γ y ∂transition P π x
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (r : S × A → ℝ) (γ : ℝ)

/-- Restart the discount clock at the next random pair. This remains meaningful at zero discount. -/
def tailSpread (x : S × A) :=
  let m := ∫ s, stateValue P π r γ s ∂P x
  ∫ ω, (pathReturn r γ ω - m)^2 ∂paths (transition P π) (transition P π x)
end

section
variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
    (K : Kernel X X) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem shifted_prefix (n : ℕ) :
    (paths K μ).map (fun ω => frestrictLe n (fun i => ω (i+1))) =
    (paths K (K ∘ₘ μ)).map (frestrictLe n) := by
  induction n with
  | zero =>
    let e : X ≃ᵐ ((i : Finset.Iic 0) → X) :=
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X)).symm
    have h := congrArg (fun ν => Measure.map e ν) (marginal_shift K μ 0)
    unfold marginal at h
    dsimp only at h
    rw [Measure.map_map e.measurable (by fun_prop),Measure.map_map e.measurable (by fun_prop)] at h
    convert h using 2
    · funext ω i
      have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
      change ω (i.val+1) = ω 1
      rw [hi]
    · funext ω i
      exact congrArg ω (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property))
  | succ n ih =>
    let F := (i : Finset.Iic n) → X
    let G := (i : Finset.Iic (n+1)) → X
    let drop : G → F := fun h i => h ⟨i.val+1,Finset.mem_Iic.mpr
      (Nat.succ_le_succ (Finset.mem_Iic.mp i.property))⟩
    let p : G × X → F × X := fun z => (drop z.1,z.2)
    let append : F × X → G := fun z i => if h : i.val ≤ n then z.1 ⟨i.val,Finset.mem_Iic.mpr h⟩ else z.2
    have hdrop : Measurable drop := measurable_of_countable _
    have hp : Measurable p := measurable_of_countable _
    have ha : Measurable append := measurable_of_countable _
    have lift (ν : Measure G) [IsProbabilityMeasure ν] :
        (ν.map drop) ⊗ₘ nextStep K n = (ν ⊗ₘ nextStep K (n+1)).map p := by
      ext s hs
      rw [Measure.compProd_apply hs,Measure.map_apply hp hs,Measure.compProd_apply (hp hs),
        lintegral_map (measurable_of_countable _) hdrop]
      rfl
    have he : (paths K (K ∘ₘ μ)).map (frestrictLe n) =
        ((paths K μ).map (frestrictLe (n+1))).map drop := by
      rw [Measure.map_map hdrop (measurable_frestrictLe _),← ih]
      rfl
    have hj : (paths K (K ∘ₘ μ)).map (frestrictLe n) ⊗ₘ nextStep K n =
        (paths K (K ∘ₘ μ)).map (fun ω => (frestrictLe n ω, ω (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    haveI : IsProbabilityMeasure ((paths K μ).map (frestrictLe (n+1))) :=
      Measure.isProbabilityMeasure_map (measurable_frestrictLe _).aemeasurable
    rw [he,lift] at hj
    have hk : (paths K μ).map (frestrictLe (n+1)) ⊗ₘ nextStep K (n+1) =
        (paths K μ).map (fun ω => (frestrictLe (n+1) ω, ω (n+2))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    rw [hk,Measure.map_map hp (by fun_prop)] at hj
    have h := congrArg (fun ν => Measure.map append ν) hj
    dsimp only at h
    rw [Measure.map_map ha (by fun_prop),Measure.map_map ha (by fun_prop)] at h
    convert h using 2
    · funext ω i
      have hi := Finset.mem_Iic.mp i.property
      simp only [Function.comp_apply,append,p,drop,frestrictLe,Finset.restrict_def]
      split
      · rfl
      · have : i.val = n+1 := by omega
        rw [this]
    · funext ω i
      have hi := Finset.mem_Iic.mp i.property
      simp only [Function.comp_apply,append,frestrictLe,Finset.restrict_def]
      split
      · rfl
      · have : i.val = n+1 := by omega
        rw [this]

/-- Dropping the first coordinate changes only the starting distribution of the Markov path. -/
theorem paths_shift :
    (paths K μ).map (fun ω i => ω (i+1)) = paths K (K ∘ₘ μ) := by
  let ν := paths K (K ∘ₘ μ)
  let Q := fun I : Finset ℕ => ν.map (I.restrict (π := fun _ => X))
  have h : IsProjectiveLimit ν Q := fun _ => rfl
  refine IsProjectiveLimit.unique (P := Q) ?_ h
  intro I
  let n := I.sup id
  have hI : I ⊆ Finset.Iic n := fun i hi => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
  have e := congrArg (fun m => Measure.map (Finset.restrict₂ (π := fun _ => X) hI) m)
    (shifted_prefix K μ n)
  dsimp only at e
  rw [Measure.map_map (measurable_of_countable _) (by fun_prop),
    Measure.map_map (measurable_of_countable _) (by fun_prop)] at e
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact e
end

section
variable {X : Type*} [MeasurableSpace X]

theorem centered_second (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hi : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ) (a : ℝ) :
    (∫ x, (f x - a)^2 ∂μ) = (∫ x, (f x)^2 ∂μ) - 2*a*(∫ x, f x ∂μ) + a^2 := by
  simp_rw [show ∀ x, (f x - a)^2 = (f x)^2 - 2*a*f x + a^2 from fun x => by ring]
  have h : Integrable (fun x => (f x)^2 - 2*a*f x) μ := hs.sub (hi.const_mul (2*a))
  rw [integral_add h (integrable_const _),
    integral_sub hs (hi.const_mul _),integral_const_mul,integral_const]
  simp

variable [Fintype X] [MeasurableSingletonClass X]
    {r : X → ℝ} {γ : ℝ}

theorem return_square (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν] (a : ℝ) :
    Integrable (fun ω => (pathReturn r γ ω - a)^2) ν := by
  have hi := pathReturn_integrable (measurable_of_countable r) hr hγ hlt ν
  apply Integrable.of_bound ((hi.sub (integrable_const a)).aestronglyMeasurable.pow 2)
    (((1-γ)⁻¹ + |a|)^2)
  filter_upwards with ω
  have h := pathReturn_bounds hr hγ hlt ω
  rw [Pi.pow_apply,Pi.sub_apply,Real.norm_eq_abs,abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_sub _ _) ?_) _
  rw [abs_of_nonneg h.1]
  exact add_le_add h.2 le_rfl

theorem return_center (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν] (a : ℝ) :
    let m := ∫ ω, pathReturn r γ ω ∂ν
    (∫ ω, (pathReturn r γ ω - a)^2 ∂ν) =
      (∫ ω, (pathReturn r γ ω - m)^2 ∂ν) + (m-a)^2 := by
  intro m
  have hi := pathReturn_integrable (measurable_of_countable r) hr hγ hlt ν
  have hs : Integrable (fun ω => (pathReturn r γ ω)^2) ν := by
    simpa only [sub_zero] using return_square hr hγ hlt ν 0
  rw [centered_second ν _ hi hs a,centered_second ν _ hi hs m]
  unfold m
  ring
end

section
variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
    (K : Kernel X X) [IsMarkovKernel K]
    {r : X → ℝ} {γ : ℝ}

theorem return_split (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : X) (m : ℝ) :
    (∫ ω, (pathReturn r γ ω - (r x + γ*m))^2 ∂paths K (Measure.dirac x)) =
      γ^2 * ∫ y, (∫ ω, (pathReturn r γ ω - m)^2 ∂paths K (Measure.dirac y)) ∂K x := by
  let ν := paths K (Measure.dirac x)
  let T (ω : ℕ → X) := fun i => ω (i+1)
  have hm : Measurable T := by unfold T; fun_prop
  have ht : ν.map T = paths K (K x) := by
    rw [show ν.map T = paths K (K ∘ₘ Measure.dirac x) from paths_shift K _,
      Measure.dirac_bind K.measurable]
  have h0 : ∀ᵐ ω ∂ν, ω 0 = x := by
    refine ae_of_ae_map (μ := ν) (f := fun ω : ℕ → X => ω 0) (measurable_pi_apply 0).aemeasurable
      (p := fun y => y = x) ?_
    change ∀ᵐ y ∂marginal K (Measure.dirac x) 0, y = x
    rw [marginal_zero]
    simp
  have hi := return_square hr hγ hlt (paths K (K x)) m
  rw [← paths_average K (K x) hi,← ht]
  rw [← ht] at hi
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h0] with ω hω
  have he : pathReturn r γ ω = r x + γ * pathReturn r γ (T ω) := by
    unfold pathReturn
    rw [(pathReturn_summable hr hγ hlt ω).tsum_eq_zero_add,hω,pow_zero,one_mul,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ',mul_assoc]
  rw [he]
  ring
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    {r : S × A → ℝ} {γ : ℝ}

theorem transition_average (q : S × A → ℝ) (x : S × A) :
    (∫ y, q y ∂transition P π x) = ∫ s, (∫ a, q (s,a) ∂π s) ∂P x := by
  rw [transition,Kernel.integral_comp (table_integrable q (transition P π x))]
  apply integral_congr_ae
  filter_upwards with s
  rw [choose_apply,integral_map measurable_prodMk_left.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

theorem pair_spread (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) :
    let m := ∫ s, stateValue P π r γ s ∂P x
    (∫ y, (actionValue P π r γ y - m)^2 ∂transition P π x) =
      rowVariance P (stateValue P π r γ) x + ∫ s, selectionVariance P π r γ s ∂P x := by
  intro m
  let v := stateValue P π r γ
  let q := actionValue P π r γ
  have h (s) : (∫ a, (q (s,a)-m)^2 ∂π s) =
      (v s-m)^2 + selectionVariance P π r γ s := by
    have e (b : ℝ) := centered_second (π s) (fun a => q (s,a))
      (table_integrable _ _) (table_integrable _ _) b
    have hv : (∫ a, q (s,a) ∂π s) = v s := ((stationary_consistency P π hr hγ hlt).1 s).symm
    change _ = (v s-m)^2 + ∫ a, (q (s,a)-v s)^2 ∂π s
    rw [e m,e (v s),hv]
    ring
  rw [transition_average]
  change (∫ s, (∫ a, (q (s,a)-m)^2 ∂π s) ∂P x) = _
  simp_rw [h]
  rw [integral_add (table_integrable _ _) (table_integrable _ _),
    centered_second (P x) v (table_integrable _ _) (table_integrable _ _) m]
  unfold rowVariance m v
  ring
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    {r : S × A → ℝ} {γ : ℝ}

theorem tail_factor (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) :
    returnVariance P π r γ x = γ^2 * tailSpread P π r γ x := by
  rw [returnVariance,(stationary_consistency P π hr hγ hlt).2 x,
    return_split (transition P π) hr hγ hlt x]
  unfold tailSpread
  rw [paths_average _ _ (return_square hr hγ hlt _ _)]

/-- Condition first on the next pair and then on the next state. -/
theorem tail_decomposition (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : S × A) :
    tailSpread P π r γ x = rowVariance P (stateValue P π r γ) x +
      (∫ y, returnVariance P π r γ y ∂transition P π x) +
      ∫ s, selectionVariance P π r γ s ∂P x := by
  let m := ∫ s, stateValue P π r γ s ∂P x
  have h (y : S × A) :
      (∫ ω, (pathReturn r γ ω - m)^2 ∂paths (transition P π) (Measure.dirac y)) =
      returnVariance P π r γ y + (actionValue P π r γ y - m)^2 :=
    return_center hr hγ hlt _ m
  change (∫ ω, (pathReturn r γ ω - m)^2 ∂paths (transition P π) (transition P π x)) = _
  rw [paths_average _ _ (return_square hr hγ hlt _ _)]
  simp_rw [h]
  rw [integral_add (table_integrable _ _) (table_integrable _ _)]
  have e := pair_spread P π hr hγ hlt x
  dsimp only at e
  unfold m
  rw [e]
  ring
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    {r : S × A → ℝ} {γ : ℝ}

/-- Stationary randomized version of Lemma 2.11, including the action-selection term. -/
theorem total_spread (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : S × A) :
    returnVariance P π r γ x = varianceRhs P π r γ x +
      γ^2 * ∫ s, selectionVariance P π r γ s ∂P x := by
  rw [tail_factor P π hr hγ hlt,tail_decomposition P π hr hγ hlt,varianceRhs]
  ring

/-- The printed expression is a lower bound, with equality for deterministic selectors. -/
theorem variance_results (r : S × A → ℝ) (γ : ℝ) :
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 →
  (∀ x, returnVariance P π r γ x = varianceRhs P π r γ x +
    γ^2 * ∫ s, selectionVariance P π r γ s ∂P x) ∧
  (∀ x, varianceRhs P π r γ x ≤ returnVariance P π r γ x) ∧
  (∀ f : S → A, let ρ := Kernel.deterministic f (measurable_of_countable f)
    ∀ x, returnVariance P ρ r γ x = varianceRhs P ρ r γ x) := by
  intro hr hγ hlt
  refine ⟨total_spread P π hr hγ hlt,?_,?_⟩
  · intro x
    rw [total_spread P π hr hγ hlt]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ =>
      integral_nonneg fun _ => sq_nonneg _))
  · intro f ρ x
    have hz (s : S) : selectionVariance P ρ r γ s = 0 := by
      rw [selectionVariance,deterministic_consistency P f hr hγ hlt s]
      simp [ρ,Kernel.deterministic_apply,integral_dirac]
    rw [total_spread P ρ hr hγ hlt]
    simp [hz]
end

end BanditRLProof.DiscountedRL
