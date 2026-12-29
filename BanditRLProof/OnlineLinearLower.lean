import BanditRLProof.OnlineEndpointRegret

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Remark 5.2, pp. 50–51.
Use a diameter pair of the closed bounded domain and the normalized difference. Theorem 5.1 and Remark 5.2 impose no symmetry about the origin.
-/

open Finset BanditRL.OnlineBetting BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

theorem bounded_diameter_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (hV : Bornology.IsBounded V.carrier) (hD : 0 < Metric.diam V.carrier) :
    ∃ v ∈ V.carrier, ∃ u ∈ V.carrier, ‖v-u‖ = Metric.diam V.carrier ∧ v ≠ u := by
  have hc := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨V.closed,hV⟩)
  obtain ⟨⟨v,u⟩,⟨hv,hu⟩,hm⟩ :=
    (hc.prod hc).exists_isMaxOn (V.nonempty.prod V.nonempty)
      (continuous_fst.dist continuous_snd).continuousOn
  have hd : dist v u = Metric.diam V.carrier :=
    le_antisymm (Metric.dist_le_diam_of_mem hV hv hu)
      (Metric.diam_le_of_forall_dist_le dist_nonneg (fun x hx y hy =>
        hm (show (x,y) ∈ V.carrier ×ˢ V.carrier from ⟨hx,hy⟩)))
  rw [dist_eq_norm] at hd
  exact ⟨v,hv,u,hu,hd,fun he => by simp [he] at hd; linarith⟩

theorem diameter_unit_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : E) (hne : v ≠ u) :
    ∃ z : E, ‖z‖ = 1 ∧ inner ℝ z (v-u) = ‖v-u‖ := by
  have hp : 0 < ‖v-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨‖v-u‖⁻¹ • (v-u),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp

theorem signed_olo_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (hV : Bornology.IsBounded V.carrier) (hD : 0 < Metric.diam V.carrier)
    (A : LinearPolicy (E := E)) (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E, (∀ t < n, ‖g t‖ = L) ∧ ∃ y ∈ V.carrier,
      Real.sqrt 2 * L * Metric.diam V.carrier * Real.sqrt (n:ℝ) / 4 ≤ linearCost A g y n := by
  obtain ⟨v,hv,u,hu,hd,hne⟩ := bounded_diameter_pair V hV hD
  obtain ⟨z,hz,ha⟩ := diameter_unit_direction v u hne
  obtain ⟨w,y,hy,he⟩ := sign_endpoint_witness A z L v u ha hL n
  rw [hd] at he
  refine ⟨signTape z L w,sign_tape_norm z L hz hL n w,y,?_,he⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl
  · exact hv
  · exact hu

theorem theorem_5_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (hV : Bornology.IsBounded V.carrier) (hD : 0 < Metric.diam V.carrier)
    (A : LinearPolicy (E := E)) (hA : Feasible V A) (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E, (∀ t < n, ‖g t‖ ≤ L ∧ linearRun A g t ∈ V.carrier) ∧
      ∃ y ∈ V.carrier, Real.sqrt 2 * L * Metric.diam V.carrier * Real.sqrt (n:ℝ) / 4 ≤
        (∑ t ∈ range n, inner ℝ (g t) (linearRun A g t)) -
        ∑ t ∈ range n, inner ℝ (g t) y := by
  obtain ⟨g,hg,y,hy,he⟩ := signed_olo_lower V hV hD A L hL n
  exact ⟨g,fun t ht => ⟨(hg t ht).le,hA t _⟩,y,hy,he⟩

end BanditRL.OnlineLower
