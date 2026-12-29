import BanditRLProof.RL.Countdown
import BanditRLProof.RL.FittedControl
/-!
Agarwal et al., June 27, 2026, Assumption 4.2 and (4.1) (printed pp. 54-55).
The low entry moves toward the start. A fixed priority for the next table
gives an empirical minimizer on every batch of deterministic transitions.
The same sparse residual controls the entire class.
-/

open MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL.Countdown BanditRLProof.DiscountedRL.FittedControl
open BanditRLProof.FixedRegression (Batch)
noncomputable section
namespace BanditRLProof.DiscountedRL.Pulse

section
/-- Move a single low score up the chain. The waiting score changes once after it reaches the top. -/
def table (t : ℕ) (x : Pair) : ℝ :=
  if waitAt x then (if t = 1001 then 9801/100 else 99)
  else if x.1.val = t+1 then 197/2 else 100

/-- All distinct candidates occur among the first 1003 tables. -/
def family : Finset (Pair → ℝ) := by
  classical
  exact (Finset.range 1003).image table

/-- Prefer the true action on ties. Wait at the top in round 1000. -/
def rule (t : ℕ) (s : Level) : Bool :=
  if s = initial ∧ t = 1000 then false else true

/-- Attach the deterministic reward and successor to every sampled pair. -/
def batch {n : ℕ} (D : Fin n → Pair) : Batch Level Bool n :=
  ⟨D,fun i => gain (D i),fun i => down (D i)⟩

end

section
theorem stable (t : ℕ) (ht : 1002 ≤ t) : table t = table 1002 := by
  funext x
  have hb : x.1.val < 1002 := x.1.isLt
  simp [table,show t ≠ 1001 by omega,show x.1.val ≠ t+1 by omega,
    show x.1.val ≠ 1003 by omega]

theorem member (t : ℕ) : table t ∈ family := by
  classical
  unfold family
  by_cases h : t < 1003
  · exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr h,rfl⟩
  exact Finset.mem_image.mpr ⟨1002,by simp,(stable t (by omega)).symm⟩

theorem represent {f : Pair → ℝ} (hf : f ∈ family) : ∃ t, f = table t := by
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hf
  exact ⟨t,ht.symm⟩

theorem table_range (t : ℕ) (x : Pair) :
    table t x ∈ Set.Icc 0 ((1-(99:ℝ)/100)⁻¹) := by
  unfold table
  split_ifs <;> norm_num

theorem selects (t : ℕ) : greedyFor (table t) (rule t) := by
  intro s a
  by_cases hs : s = initial
  · subst s
    have h : initial.val = 1001 := rfl
    have ht : 1001 = t+1 ↔ t = 1000 := by omega
    cases a <;> by_cases he : t = 1000 <;> simp [rule,table,waitAt,h,ht,he] <;>
      (try split_ifs) <;> norm_num
  · simp [rule,table,waitAt,hs]

theorem forced (f : Level → Bool) (hf : greedyFor (table 1000) f) : f initial = false := by
  have h := hf initial false
  cases he : f initial
  · rfl
  · rw [he] at h
    norm_num [table,waitAt,initial] at h

theorem properties :
  family.Nonempty ∧ family.card ≤ 1003 ∧
  (∀ f ∈ family, ∀ x, f x ∈ Set.Icc 0 ((1-(99:ℝ)/100)⁻¹)) ∧
  (∀ t, table t ∈ family) ∧ (∀ t, greedyFor (table t) (rule t)) ∧
  (∀ f, greedyFor (table 1000) f → f initial = false) := by
  refine ⟨⟨_,member 0⟩,?_,?_,member,selects,forced⟩
  · exact Finset.card_image_le.trans (Finset.card_range _).le
  · intro f hf
    obtain ⟨t,rfl⟩ := represent hf
    exact table_range t
end

section
theorem realized (t : ℕ) (s : Level) :
    maxValue (table t) s = table t (s,rule t s) := by
  have h : IsGreatest (Set.range (fun a => table t (s,a))) (table t (s,rule t s)) :=
    ⟨⟨_,rfl⟩,by rintro _ ⟨a,rfl⟩; exact selects t s a⟩
  exact h.csSup_eq

theorem actual_label (t : ℕ) (x : Pair) :
    backup step gain (99/100) (table t) x =
      label (99/100) (table t) (gain x) (down x) := by
  rw [backup,step,Kernel.deterministic_apply,integral_dirac]
  rfl

theorem waiting_backup (t : ℕ) :
    backup step gain (99/100) (table t) (initial,false) = table (t+1) (initial,false) := by
  rw [actual_label,label,realized]
  have h : down (initial,false) = initial := by simp [down,waitAt]
  rw [h]
  have hx : initial.val = 1001 := rfl
  by_cases ht : t = 1000
  · subst t
    norm_num [gain,waitAt,rule,table,hx]
  · have hn : t+1 ≠ 1001 := by omega
    norm_num [gain,waitAt,rule,table,hx,ht,hn,Ne.symm hn]

theorem moving_backup (t : ℕ) (x : Pair) (hx : ¬ waitAt x) :
    backup step gain (99/100) (table t) x =
      if x.1.val = t+2 then 19703/200 else 100 := by
  have hd : down x ≠ initial := by
    intro h
    have hval := congrArg Fin.val h
    rw [down,if_neg hx] at hval
    change x.1.val - 1 = 1001 at hval
    have hlt : x.1.val < 1002 := x.1.isLt
    omega
  have hm : (down x).val = t+1 ↔ x.1.val = t+2 := by
    rw [down,if_neg hx]
    change x.1.val - 1 = t+1 ↔ _
    omega
  have ha : ¬ waitAt (down x,rule t (down x)) := fun h => hd (congrArg Prod.fst h)
  rw [actual_label,label,realized,gain,if_neg hx, table,if_neg ha]
  simp only [hm]
  split <;> norm_num
end

section
theorem nearest (t : ℕ) (f : Pair → ℝ) (hf : f ∈ family) (x : Pair) :
    (table (t+1) x - backup step gain (99/100) (table t) x)^2 ≤
    (f x - backup step gain (99/100) (table t) x)^2 := by
  by_cases hw : waitAt x
  · rw [show x = (initial,false) from hw,waiting_backup,sub_self]
    simpa using sq_nonneg (f (initial,false) - table (t+1) (initial,false))
  obtain ⟨k,rfl⟩ := represent hf
  rw [moving_backup t x hw,table,if_neg hw,table,if_neg hw]
  split_ifs <;> norm_num

theorem empirical_path :
  (∀ t, ∀ f ∈ family, ∀ x,
    (table (t+1) x - backup step gain (99/100) (table t) x)^2 ≤
    (f x - backup step gain (99/100) (table t) x)^2) ∧
  ∀ (n : ℕ) (D : Fin n → Pair), fits (99/100) family (batch D) table := by
  refine ⟨nearest,?_⟩
  intro n D
  refine ⟨member,?_⟩
  intro t f hf
  apply Finset.sum_le_sum
  intro i _
  have h := nearest t f hf (D i)
  rw [actual_label] at h
  exact h
end

section
theorem weighted (t : ℕ) (x : Pair) :
    logging.real {x} * (table (t+1) x - backup step gain (99/100) (table t) x)^2 ≤
      if x.1.val = t+2 then 3/30680000 else 0 := by
  by_cases hw : waitAt x
  · rw [show x = (initial,false) from hw,waiting_backup,sub_self]
    split <;> norm_num
  rw [moving_backup t x hw,table,if_neg hw]
  by_cases he : x.1.val = t+2
  · have hx : transient x := by
      refine ⟨?_,hw⟩
      intro h
      rw [h] at he
      change 0 = t+2 at he
      omega
    rw [(mass.2 x).1 hx]
    norm_num [he]
  · norm_num [he]

theorem sparse (t : ℕ) :
    (∑ s : Level, if s.val = t+2 then (3:ℝ)/15340000 else 0) ≤ 3/15340000 := by
  by_cases h : ∃ s : Level, s.val = t+2
  · obtain ⟨s,hs⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro y _ hy
      exact if_neg (fun he => hy (Fin.ext (he.trans hs.symm)))
    · simp
  · push Not at h
    norm_num [h]

theorem residual_step (t : ℕ) :
    error step gain (99/100) logging (table t) (table (t+1)) ≤ 3/15340000 := by
  haveI := mass.1
  rw [error,integral_fintype (Integrable.of_finite),Fintype.sum_prod_type]
  refine le_trans ?_ (sparse t)
  apply Finset.sum_le_sum
  intro s _
  rw [Fintype.sum_bool,smul_eq_mul,smul_eq_mul]
  apply le_trans (add_le_add (weighted t (s,true)) (weighted t (s,false)))
  dsimp only
  split <;> norm_num

theorem residual :
  (∀ t, error step gain (99/100) logging (table t) (table (t+1)) ≤ 3/15340000) ∧
  inherent step gain (99/100) logging family ≤ 3/15340000 := by
  refine ⟨residual_step,?_⟩
  obtain ⟨g,hg,he⟩ := worst_attained step gain (99/100) logging family properties.1
  obtain ⟨t,rfl⟩ := represent hg
  rw [← he,bestError]
  refine le_trans ?_ (residual_step t)
  exact csInf_le (family.finite_toSet.image _).bddBelow ⟨_,member (t+1),rfl⟩
end

end BanditRLProof.DiscountedRL.Pulse
