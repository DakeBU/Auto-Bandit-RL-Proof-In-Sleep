import BanditRLProof.RL.SymmetricDimension
import BanditRLProof.RL.ScorePerturbation
import BanditRLProof.RL.VolumeCover
import BanditRLProof.RL.UniformGap
import BanditRLProof.RL.ProductCover
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
Agarwal et al., June 27, 2026. Lemma A.15 and the fixed-offset remark, pp. 193–194. Cover weights, bonus
coefficients and admissible symmetric inverses, then count their image in the uniform metric.
-/

open Set Metric Matrix BanditRLProof.OFUL
open scoped Matrix.Norms.Frobenius NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.Covering

/-- Clipped statewise maxima with a single feasible triple across all states and a common offset. -/
def valueSet {d : ℕ} {S A : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (u : S → A → ℝ) (L B l H : ℝ) :
    Set (BoundedContinuousFunction S ℝ) :=
  {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (V : Matrix (Fin d) (Fin d) ℝ),
    ‖w‖ ≤ L ∧ b ∈ Icc 0 B ∧ (V - Matrix.scalar (Fin d) l).PosSemidef ∧
    ∀ s, ∃ v : ℝ, IsGreatest (range fun a => u s a + optimisticScore w V b (φ s a)) v ∧
      f s = min H (max 0 v)}

theorem log_product_estimate {N X Y Z : ℕ∞} (hp : 0 < N) (h : N ≤ X * (Y * Z))
    (hx : X ≠ ⊤) (hy : Y ≠ ⊤) (hz : Z ≠ ⊤)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {m k : ℕ}
    (h1 : (X.toNat : ℝ) ≤ a^m) (h2 : (Y.toNat : ℝ) ≤ b) (h3 : (Z.toNat : ℝ) ≤ c^k) :
    N ≠ ⊤ ∧ Real.log (N.toNat : ℝ) ≤
      m * Real.log a + Real.log b + k * Real.log c := by
  have hfin : X * (Y * Z) ≠ ⊤ := by
    rw [← ENat.coe_toNat hx,← ENat.coe_toNat hy,← ENat.coe_toNat hz,
      ← Nat.cast_mul,← Nat.cast_mul]
    exact ENat.coe_ne_top _
  have hN := ne_top_of_le_ne_top hfin h
  have h0 : 0 < (N.toNat : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt ENat.toNat_eq_zero.mp (not_or.mpr ⟨hp.ne',hN⟩))
  have hn : (N.toNat : ℝ) ≤ ((X * (Y * Z)).toNat : ℝ) :=
    Nat.cast_le.mpr (ENat.toNat_le_toNat h hfin)
  rw [ENat.toNat_mul,ENat.toNat_mul,Nat.cast_mul,Nat.cast_mul] at hn
  have hbnd := hn.trans (mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) hb.le)
    (by positivity) (by positivity))
  refine ⟨hN,(Real.log_le_log h0 hbnd).trans_eq ?_⟩
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hb.ne' (by positivity),
    Real.log_pow,Real.log_pow,add_assoc]

theorem max_clip_dist {S A : Type*} [TopologicalSpace S]
    (g h : A → S → ℝ) (G K : S → ℝ) (M r : ℝ) (hM : 0 < M) (hr : 0 ≤ r)
    (f k : BoundedContinuousFunction S ℝ)
    (hg : ∀ s, IsGreatest (Set.range fun a => g a s) (G s))
    (hh : ∀ s, IsGreatest (Set.range fun a => h a s) (K s))
    (hf : ∀ s, f s = min M (max 0 (G s))) (hk : ∀ s, k s = min M (max 0 (K s)))
    (ht : ∀ a s, |g a s - h a s| ≤ r) : dist f k ≤ r := by
  obtain ⟨ha,hc⟩ := uniform_contractions g h G K
  have hu : (⨆ a, uniformGap (g a) (h a)) ≤ ENNReal.ofReal r :=
    iSup_le fun a => iSup_le fun s => ENNReal.ofReal_le_ofReal (ht a s)
  have hv := (hc M hM).trans ((ha hg hh).trans hu)
  apply (BoundedContinuousFunction.dist_le hr).mpr
  intro s
  rw [Real.dist_eq,hf,hk]
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp ((le_iSup
    (fun t => ENNReal.ofReal |min M (max 0 (G t)) - min M (max 0 (K t))|) s).trans hv)

theorem three_scales {d : ℕ} {S A : Type*} [TopologicalSpace S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (u : S → A → ℝ) {B l H ε : ℝ}
    (hφ : ∀ s a, ‖φ s a‖ ≤ 1) (hB : 0 < B) (hl : 0 < l) (hH : 0 < H) (he : 0 < ε)
    (w w' : EuclideanSpace ℝ (Fin d)) (b b' : ℝ) (V W : Matrix (Fin d) (Fin d) ℝ)
    (hb : b ∈ Icc 0 B) (hb' : b' ∈ Icc 0 B)
    (hV : (V - Matrix.scalar (Fin d) l).PosSemidef)
    (hW : (W - Matrix.scalar (Fin d) l).PosSemidef)
    (f k : BoundedContinuousFunction S ℝ)
    (hf : ∀ s, ∃ v : ℝ, IsGreatest (range fun a => u s a + optimisticScore w V b (φ s a)) v ∧
      f s = min H (max 0 v))
    (hk : ∀ s, ∃ v : ℝ, IsGreatest (range fun a => u s a + optimisticScore w' W b' (φ s a)) v ∧
      k s = min H (max 0 v))
    (dw : ‖w - w'‖ ≤ ε / 3) (db : |b - b'| ≤ Real.sqrt l * ε / 3)
    (dv : ‖V⁻¹ - W⁻¹‖ ≤ (ε / (3 * B))^2) : dist f k ≤ ε := by
  choose G hg hfg using hf
  choose K hh hkh using hk
  apply max_clip_dist (fun a s => u s a + optimisticScore w V b (φ s a))
    (fun a s => u s a + optimisticScore w' W b' (φ s a)) G K H ε hH he.le f k hg hh hfg hkh
  intro a s
  refine (score_perturbation (φ s a) w w' (u s a) b b' B l V W (hφ s a) hl hb hb' hV hW).2.trans ?_
  have h2 : |b - b'| / Real.sqrt l ≤ ε / 3 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hl)).mpr
    linarith only [db]
  have h3 : B * Real.sqrt ‖V⁻¹ - W⁻¹‖ ≤ ε / 3 := by
    have h := Real.sqrt_le_sqrt dv
    rw [Real.sqrt_sq (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left h hB.le).trans_eq (by field_simp)
  linarith only [dw,h2,h3]

theorem clipped_maximum {S A : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (g : S → A → ℝ) (H : ℝ) (hH : 0 < H) :
    ∃ f : BoundedContinuousFunction S ℝ, ∀ s, f s = min H (max 0 (sSup (range (g s)))) := by
  let v : S → ℝ := fun s => min H (max 0 (sSup (range (g s))))
  have hlo (s : S) : 0 ≤ v s := le_min hH.le (le_max_left _ _)
  have hhi (s : S) : v s ≤ H := min_le_left _ _
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨v,continuous_of_discreteTopology⟩ H ?_,fun _ => rfl⟩
  intro s t
  change dist (v s) (v t) ≤ H
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [hlo s,hlo t,hhi s,hhi t]

theorem parameter_log {d : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (hd : Module.finrank ℝ T = d * (d + 1) / 2)
    (Z : Set T) {L B l ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hl : 0 < l) (he : 0 < ε)
    (hZ : Z ⊆ closedBall 0 (Real.sqrt d / l))
    {a b c : ℝ≥0} (ha : (a : ℝ) = ε / 3) (hb : (b : ℝ) = Real.sqrt l * ε / 3)
    (hc : (c : ℝ) = (ε / (3 * B))^2) {N : ℕ∞} (h0 : 0 < N)
    (hp : N ≤ coveringNumber a (closedBall (0 : EuclideanSpace ℝ (Fin d)) L) *
      (coveringNumber b (Icc 0 B) * coveringNumber c Z)) :
    N ≠ ⊤ ∧ Real.log (N.toNat : ℝ) ≤
      d * Real.log (1 + 6 * L / ε) + Real.log (1 + 6 * B / (Real.sqrt l * ε)) +
      ((d : ℝ) * (d + 1) / 2) * Real.log (1 + 18 * B^2 * Real.sqrt d / (l * ε^2)) := by
  have hI : Icc 0 B ⊆ closedBall 0 B := by
    intro t ht
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2
  obtain ⟨_,hx,h1⟩ := volume_cover (closedBall (0 : EuclideanSpace ℝ (Fin d)) L)
    L hL.le Set.Subset.rfl a (show 0 < (a : ℝ) by rw [ha]; positivity)
  obtain ⟨_,hy,h2⟩ := volume_cover _ B hB.le hI b (show 0 < (b : ℝ) by rw [hb]; positivity)
  obtain ⟨_,hz,h3⟩ := volume_cover _ (Real.sqrt d / l) (by positivity) hZ c
    (show 0 < (c : ℝ) by rw [hc]; positivity)
  rw [finrank_euclideanSpace,Fintype.card_fin,ha,
    show 2 * L / (ε / 3) = 6 * L / ε by ring] at h1
  rw [Module.finrank_self,pow_one,hb,
    show 2 * B / (Real.sqrt l * ε / 3) = 6 * B / (Real.sqrt l * ε) by ring] at h2
  rw [hd,hc,show 2 * (Real.sqrt d / l) / (ε / (3 * B))^2 =
    18 * B^2 * Real.sqrt d / (l * ε^2) by field_simp; ring] at h3
  have ht := log_product_estimate h0 hp hx hy hz (m := d) (k := d * (d+1) / 2)
    (a := 1 + 6 * L / ε) (b := 1 + 6 * B / (Real.sqrt l * ε))
    (c := 1 + 18 * B^2 * Real.sqrt d / (l * ε^2)) (by positivity) (by positivity)
    (by positivity) h1 h2 h3
  rw [Nat.cast_div (Nat.two_dvd_mul_add_one d) (by norm_num : (↑(2:ℕ) : ℝ) ≠ 0)] at ht
  push_cast at ht
  exact ht

theorem value_cover :
  ∀ {d : ℕ} {S A : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (u : S → A → ℝ) (L B l H : ℝ),
    (∀ s a, ‖φ s a‖ ≤ 1) → 0 < L → 0 < B → 0 < l → 1 ≤ H →
    (∀ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (V : Matrix (Fin d) (Fin d) ℝ),
      ‖w‖ ≤ L → b ∈ Icc 0 B → (V - Matrix.scalar (Fin d) l).PosSemidef →
      ∀ s, ∃ v : ℝ, IsGreatest (range fun a => u s a + optimisticScore w V b (φ s a)) v) →
    ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
    let N := coveringNumber ε (valueSet φ u L B l H)
    0 < N ∧ N ≠ ⊤ ∧
    Real.log (N.toNat : ℝ) ≤
      d * Real.log (1 + 6 * L / (ε : ℝ)) +
      Real.log (1 + 6 * B / (Real.sqrt l * (ε : ℝ))) +
      ((d : ℝ) * (d + 1) / 2) *
        Real.log (1 + 18 * B^2 * Real.sqrt d / (l * (ε : ℝ)^2)) := by
  intro d S A ts ds φ u L B l H hφ hL hB hl hH hat ε he _
  have he' : 0 < (ε : ℝ) := he
  have hH' := zero_lt_one.trans_le hH
  let T := selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)
  let X := closedBall (0 : EuclideanSpace ℝ (Fin d)) L
  let Y := Icc 0 B
  let Z : Set ↥T := {p | ∃ V : Matrix (Fin d) (Fin d) ℝ,
    (V - Matrix.scalar (Fin d) l).PosSemidef ∧ V⁻¹ = p.val}
  have hZ : Z ⊆ closedBall 0 (Real.sqrt d / l) := by
    rintro p ⟨V,hV,hp⟩
    rw [Metric.mem_closedBall]
    change dist p.val (0 : Matrix (Fin d) (Fin d) ℝ) ≤ _
    rw [dist_zero_right,← hp]
    exact (inverse_geometry hl V hV).2.1
  have hX (w : EuclideanSpace ℝ (Fin d)) : w ∈ X ↔ ‖w‖ ≤ L := by
    rw [show X = closedBall 0 L from rfl,Metric.mem_closedBall,dist_zero_right]
  have hinv (V : Matrix (Fin d) (Fin d) ℝ) (hV : (V - Matrix.scalar (Fin d) l).PosSemidef) :
      V⁻¹⁻¹ = V := by
    have hv : V.PosDef := by
      simpa only [add_sub_cancel] using (scalarIdentity_posDef l hl).add_posSemidef hV
    letI := hv.isUnit.invertible
    exact Matrix.inv_inv_of_invertible V
  choose eval ev using fun (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) =>
      clipped_maximum (fun s a => u s a + optimisticScore w V b (φ s a)) H hH'
  let F := fun (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (p : ↥T) => eval w b p.val⁻¹
  have hs (w) (hw : w ∈ X) (b) (hb : b ∈ Y) (p : ↥T) (V : Matrix (Fin d) (Fin d) ℝ)
      (hV : (V - Matrix.scalar (Fin d) l).PosSemidef) (hp : V⁻¹ = p.val) (s : S) :
      ∃ v : ℝ, IsGreatest (range fun a => u s a + optimisticScore w V b (φ s a)) v ∧
        F w b p s = min H (max 0 v) := by
    obtain ⟨v,hv⟩ := hat w b V ((hX w).mp hw) hb hV s
    refine ⟨v,hv,?_⟩
    change eval w b p.val⁻¹ s = _
    rw [← hp,hinv V hV,ev w b V s,hv.csSup_eq]
  have hclass : valueSet φ u L B l H =
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ↥T => F p.1 p.2.1 p.2.2) '' (X ×ˢ Y ×ˢ Z) := by
    ext f
    constructor
    · rintro ⟨w,b,V,hw,hb,hV,hf⟩
      let p : ↥T := ⟨V⁻¹,(inverse_geometry hl V hV).1⟩
      refine ⟨(w,b,p),⟨(hX w).mpr hw,hb,V,hV,rfl⟩,?_⟩
      apply BoundedContinuousFunction.ext
      intro s
      obtain ⟨a,ha,hfa⟩ := hf s
      obtain ⟨c,hc,hfc⟩ := hs w ((hX w).mpr hw) b hb p V hV rfl s
      exact hfc.trans ((congrArg (fun v => min H (max 0 v)) (hc.unique ha)).trans hfa.symm)
    · rintro ⟨⟨w,b,p⟩,⟨hw,hb,V,hV,hp⟩,rfl⟩
      exact ⟨w,b,V,(hX w).mp hw,hb,hV,hs w hw b hb p V hV hp⟩
  have hn : (valueSet φ u L B l H).Nonempty := by
    let V := Matrix.scalar (Fin d) l
    have hV : (V - Matrix.scalar (Fin d) l).PosSemidef := by
      rw [show V = Matrix.scalar (Fin d) l from rfl,sub_self]
      exact Matrix.PosSemidef.zero
    let p : ↥T := ⟨V⁻¹,(inverse_geometry hl V hV).1⟩
    have hw : 0 ∈ X := Metric.mem_closedBall_self hL.le
    have hb : 0 ∈ Y := ⟨le_rfl,hB.le⟩
    exact ⟨F 0 0 p,0,0,V,(hX 0).mp hw,hb,hV,hs 0 hw 0 hb p V hV rfl⟩
  have h0 : 0 < coveringNumber ε (valueSet φ u L B l H) :=
    pos_of_ne_zero (mt Metric.coveringNumber_eq_zero.mp hn.ne_empty)
  let a : ℝ≥0 := ⟨(ε : ℝ)/3,by positivity⟩
  let b : ℝ≥0 := ⟨Real.sqrt l * (ε : ℝ)/3,by positivity⟩
  let c : ℝ≥0 := ⟨((ε : ℝ)/(3*B))^2,by positivity⟩
  refine ⟨h0,parameter_log (symmetric_dimension d) Z hL hB hl he' hZ
    (a := a) (b := b) (c := c) rfl rfl rfl h0 ?_⟩
  rw [hclass]
  apply product_cover X Y Z F a b c ε
  rintro w hw w' hw' r hr r' hr' p ⟨V,hV,hp⟩ q ⟨W,hW,hq⟩ dw db dv
  rw [dist_eq_norm] at dw
  rw [Real.dist_eq] at db
  change dist p.val q.val ≤ _ at dv
  rw [dist_eq_norm,← hp,← hq] at dv
  exact three_scales φ u hφ hB hl hH' he' w w' r r' V W hr hr' hV hW (F w r p) (F w' r' q)
    (hs w hw r hr p V hV hp) (hs w' hw' r' hr' q W hW hq) dw db dv

end BanditRLProof.RL.Covering
