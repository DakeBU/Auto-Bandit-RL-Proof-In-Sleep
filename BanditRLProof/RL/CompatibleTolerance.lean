import BanditRLProof.RL.RankRounds
import BanditRLProof.RL.AllocatedError

/-!
Agarwal et al., June 27, 2026. Sufficient alternative to the implicit prescription on p. 100.
A finite set of rate evaluations ensures compatibility, without ensuring a small error.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem rounds_antitone (H d : ℕ) (B C : ℝ) (hh : 0 < H) (hd : 0 < d)
    (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    rankRounds H d B C y ≤ rankRounds H d B C x := by
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rankLog
  apply Real.log_le_log
  · unfold rankRatio
    positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hx.le hxy 2)) le_rfl

theorem compatible_tolerance :
  ∀ (H d m : ℕ) (B C δ : ℝ) (rate : ℕ → ℝ → ℝ),
    0 < H → 0 < d → 0 < m → 1 ≤ B → 1 ≤ C → 0 < δ → δ < 1 →
    ∃ ε : ℝ, 0 < ε ∧
      let T := rankRounds H d B C ε
      0 < T ∧ T ≤ rankRounds H d B C 1 ∧
      0 < δ / (T * (H:ℝ)) ∧ δ / (T * (H:ℝ)) < 1 ∧
      rate m (δ / (T * (H:ℝ))) ≤ ε := by
  intro H d m B C δ rate hh hd _ hb hc hp hp'
  let n := rankRounds H d B C 1
  have hn : 0 < n := (rank_rounds H d B C 1 hh hd hb hc zero_lt_one).1
  let f := fun t : ℕ => rate m (δ / (t * (H:ℝ)))
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) f
    ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let ε := max 1 (f k)
  have hu : 1 ≤ ε := le_max_left _ _
  have he := zero_lt_one.trans_le hu
  let T := rankRounds H d B C ε
  have ht : 0 < T := (rank_rounds H d B C ε hh hd hb hc he).1
  have htn : T ≤ n := rounds_antitone H d B C hh hd 1 ε zero_lt_one hu
  obtain ⟨hp1,hp2,_⟩ := allocated_radius 1 1 H T m δ hh ht hp hp'
  exact ⟨ε,he,ht,htn,hp1,hp2,(hmax T (Finset.mem_Icc.mpr ⟨ht,htn⟩)).trans
    (le_max_right _ _)⟩

end BanditRLProof.RL.BellmanRank
