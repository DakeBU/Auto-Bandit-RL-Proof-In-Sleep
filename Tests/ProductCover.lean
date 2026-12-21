import BanditRLProof.RL.ProductCover

open Set Metric
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering

namespace Tests.ProductCoverCanary

theorem empty_factor (F G : Set ℝ) :
    coveringNumber 0 ((fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 + p.2.2) '' (F ×ˢ G ×ˢ ∅)) ≤
      coveringNumber 0 F * (coveringNumber 0 G * coveringNumber 0 (∅ : Set ℝ)) := by
  apply product_cover F G (∅ : Set ℝ) (fun x y z => x+y+z) 0 0 0 0
  simp

theorem forget_two (F G H : Set ℝ) :
    coveringNumber 1 ((fun p : ℝ × ℝ × ℝ => p.1) '' (F ×ˢ G ×ˢ H)) ≤
      coveringNumber 1 F * (coveringNumber 2 G * coveringNumber 3 H) :=
  product_cover F G H (fun x _ _ => x) 1 2 3 1
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hx _ _ => hx)

end Tests.ProductCoverCanary
