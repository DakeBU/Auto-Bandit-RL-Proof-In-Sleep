import BanditRLProof.OnlineAsymptoticWindow

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Bracket the infimum of feasible guarantees for a deterministic scalar strategy.
-/

open Filter BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

def scalarCeilings (n : ℕ) (U L ε : ℝ) : Set ℝ :=
  {b | ∃ P : LinearPolicy (E := ℝ), ∀ g : ℕ → ℝ, (∀ i < n, ‖g i‖ ≤ L) →
    linearCost P g 0 n ≤ ε ∧ ∀ u : ℝ, |u| = U → linearCost P g u n ≤ b}

def scalarValue (n : ℕ) (U L ε : ℝ) : ℝ :=
  sInf (scalarCeilings n U L ε)

theorem ceiling_floor (n : ℕ) (hev : Even n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε)
    (ha : 1 ≤ biasLevel n U L ε) (hu : biasLevel n U L ε ≤ Real.sqrt n/2)
    (b : ℝ) (hb : b ∈ scalarCeilings n U L ε) :
    unconstrainedRate n U L ε ≤ b := by
  obtain ⟨P,hP⟩ := hb
  obtain ⟨g,hg,u,habs,hfloor⟩ := finite_rate_witness P n U L ε hU hL he ha hu hev
    (fun x hx => (hP x hx).1)
  have hlegal : ∀ i < n, ‖g i‖ ≤ L := fun i hi => by simpa only [Real.norm_eq_abs] using (hg i hi).le
  rw [← real_regret_sum] at hfloor
  exact hfloor.trans ((hP g hlegal).2 u habs)

theorem ceiling_attainable (n : ℕ) (hn : 1 < n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε) :
    tunedRate n U L ε ∈ scalarCeilings n U L ε := by
  have h := horizon_guarantee n hn L ε hL he
  refine ⟨tiltPair L ε (horizonTilt n L), ?_⟩
  intro g hg
  refine ⟨h.1 g n hg, ?_⟩
  intro u hu
  have hnz : u ≠ 0 := abs_pos.mp (hU.trans_eq hu.symm)
  simpa only [hu] using h.2 g hg u hnz

theorem scalar_sandwich (n : ℕ) (hn : 1 < n) (hev : Even n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε)
    (ha : 1 ≤ biasLevel n U L ε) (hu : biasLevel n U L ε ≤ Real.sqrt n/2) :
    unconstrainedRate n U L ε ≤ scalarValue n U L ε ∧ scalarValue n U L ε ≤ tunedRate n U L ε := by
  have hf := ceiling_floor n hev U L ε hU hL he ha hu
  have hb := ceiling_attainable n hn U L ε hU hL he
  exact ⟨le_csInf ⟨_, hb⟩ hf, csInf_le ⟨_, fun b h => hf b h⟩ hb⟩

end BanditRL.OnlineLower
