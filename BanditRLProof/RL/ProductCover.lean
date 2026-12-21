import BanditRLProof.RL.InternalCover

/-!
Agarwal et al., June 27, 2026. Proof of Lemma A.15, p. 194. Only the abstract product of three nets.
The map must send close admissible triples to close outputs.
-/

open Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.Covering

theorem product_cover :
  ∀ {X Y Z W : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace W]
    (F : Set X) (G : Set Y) (H : Set Z) (f : X → Y → Z → W) (a b c ε : ℝ≥0),
    (∀ x ∈ F, ∀ x' ∈ F, ∀ y ∈ G, ∀ y' ∈ G, ∀ z ∈ H, ∀ z' ∈ H,
      dist x x' ≤ (a : ℝ) → dist y y' ≤ (b : ℝ) → dist z z' ≤ (c : ℝ) →
      dist (f x y z) (f x' y' z') ≤ (ε : ℝ)) →
    coveringNumber ε ((fun p : X × Y × Z => f p.1 p.2.1 p.2.2) '' (F ×ˢ G ×ˢ H)) ≤
      coveringNumber a F * (coveringNumber b G * coveringNumber c H) := by
  intro X Y Z W ix iy iz iw F G H f a b c ε hm
  obtain ⟨U,hU,hu,eu⟩ := (internal_cover F a).2.1
  obtain ⟨V,hV,hv,ev⟩ := (internal_cover G b).2.1
  obtain ⟨T,hT,ht,et⟩ := (internal_cover H c).2.1
  let φ (p : X × Y × Z) := f p.1 p.2.1 p.2.2
  have hi : φ '' (U ×ˢ V ×ˢ T) ⊆ φ '' (F ×ˢ G ×ˢ H) :=
    Set.image_mono (Set.prod_mono hU (Set.prod_mono hV hT))
  have hc : IsCover ε (φ '' (F ×ˢ G ×ˢ H)) (φ '' (U ×ˢ V ×ˢ T)) := by
    apply ((internal_cover _ _).1 _).mpr
    rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain ⟨x',hx',dx⟩ := ((internal_cover _ _).1 _).mp hu x hx
    obtain ⟨y',hy',dy⟩ := ((internal_cover _ _).1 _).mp hv y hy
    obtain ⟨z',hz',dz⟩ := ((internal_cover _ _).1 _).mp ht z hz
    exact ⟨φ (x',y',z'),⟨(x',y',z'),⟨hx',hy',hz'⟩,rfl⟩,
      hm x hx x' (hU hx') y hy y' (hV hy') z hz z' (hT hz') dx dy dz⟩
  have h := (hc.coveringNumber_le_encard hi).trans (Set.encard_image_le φ _)
  rw [Set.encard_prod,Set.encard_prod,eu,ev,et] at h
  exact h

end BanditRLProof.RL.Covering
