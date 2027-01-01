import BanditRLProof.OnlineKTRateSchedule

/-!
A replacement bound for equation (13.2) of Orabona v10, printed page 216.
Keep the same step size and algorithms. Use the variable-step inequality on
the actual unit ball, then combine with the scalar guarantee via Theorem 12.16.
-/

namespace BanditRL.OnlineKTRate
open BanditRL.OnlineMagnitudeDirection BanditRL.OnlineLearning BanditRL.OnlineSubgradientDescent
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem direction_bound {L : ℝ} (hL : 0 < L) (g : ℕ → E →L[ℝ] ℝ) (T : ℕ)
    (hT : 0 < T) (hb : ∀ t < T, ‖g t‖ ≤ L) (u : E) (hu : ‖u‖ ≤ 1) :
    comparatorRegret (directionLoss g) (direction (osd L) g) u T ≤
      (5/2) * L * Real.sqrt (2 * (T:ℝ)) := by
  let p := iterate (ball E) (eta L) (linear g) 0
  have hd : ∀ x ∈ (ball E).carrier, ∀ y ∈ (ball E).carrier, ‖x-y‖ ≤ 2 := by
    intro x hx y hy
    simp [ball] at hx hy
    exact (norm_sub_le x y).trans (by linarith)
  have h := regret_variable_bound (ball E) (eta L) (linear g) 0 (by simp [ball]) T hT
    (fun i _ => eta_pos hL i) (fun i _ => eta_anti hL i) (fun i _ => linear_sub g i)
    2 hd u (by simpa [ball] using hu)
  have eq : comparatorRegret (directionLoss g) (direction (osd L) g) u T =
      regret (ball E) (eta L) (linear g) 0 u T := by
    rw [direction_eq,comparatorRegret_eq_sum]
    simp [regret,linear,directionLoss]
  rw [eq]
  refine h.trans ?_
  apply le_trans (sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
    (eta_pos hL (T-1)).le)))
  rw [diameter_term hL T hT]
  have s : (∑ t ∈ range T, eta L t / 2 * ‖currentSubgradient (linear g t) (p t)‖ ^ 2)
      ≤ L / 2 * Real.sqrt (2 * (T:ℝ)) := by
    refine le_trans (sum_le_sum ?_) (eta_sum hL T)
    intro i hi
    rw [norm_current]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i (mem_range.mp hi)) 2)
      (div_nonneg (eta_pos hL i).le (by norm_num))
  exact (add_le_add le_rfl s).trans_eq (by ring)

/-- Both arbitrary supporting feedback and the causal full-loss selector.
The numerical constant is sufficient. Sharpness remains open. -/
theorem replacement :
  ∀ (ε L : ℝ), 0 < ε → 0 < L → ∀ (T : ℕ) (loss : ℕ → E → ℝ),
  (∀ t < T, ∀ x y, |loss t x - loss t y| ≤ L * ‖x - y‖) →
  (∀ (g : ℕ → E →L[ℝ] ℝ),
    (∀ t < T, ∀ v, loss t (play (osd L) (kt ε L) g t) +
       g t (v - play (osd L) (kt ε L) g t) ≤ loss t v) →
    ∀ u, comparatorRegret loss (play (osd L) (kt ε L) g) u T ≤ guarantee ε L T ‖u‖) ∧
  ((∀ t < T, ∀ x, ∃ f : E →L[ℝ] ℝ, ∀ v, loss t x + f (v - x) ≤ loss t v) →
    ∀ u, comparatorRegret loss
      (play (osd L) (kt ε L) (runFeedback (osd L) (kt ε L) loss)) u T ≤ guarantee ε L T ‖u‖) := by
  intro ε L hε hL T loss hl
  suffices main : ∀ g : ℕ → E →L[ℝ] ℝ,
      (∀ t < T, ∀ v, loss t (play (osd L) (kt ε L) g t) +
        g t (v - play (osd L) (kt ε L) g t) ≤ loss t v) →
      ∀ u, comparatorRegret loss (play (osd L) (kt ε L) g) u T ≤ guarantee ε L T ‖u‖ from
    ⟨main,fun hs => main _ (finite_supports (osd L) (kt ε L) loss T hs)⟩
  intro g hg u
  by_cases hT : T = 0
  · subst T
    simp [comparatorRegret,guarantee,(mul_pos hL hε).le]
  have ht := Nat.pos_of_ne_zero hT
  have hb : ∀ i < T, ‖g i‖ ≤ L :=
    fun i hi => bound_support hL (loss i) _ (g i) (hl i hi) (hg i hi)
  obtain ⟨hub,hsplit,hzero⟩ := split_regret (osd L) (kt ε L) g loss T hg
  have sc := scalar_bound ε L hε hL (osd L) g T ht hb ‖u‖ (norm_nonneg _)
  by_cases hu : u = 0
  · subst u
    rw [norm_zero] at sc
    refine hzero.trans (sc.trans_eq ?_)
    simp [guarantee,mul_comm]
  obtain ⟨hn,he⟩ := hsplit u hu
  have hd := direction_bound hL g T ht hb (‖u‖⁻¹ • u) hn.le
  refine (hub u).trans ?_
  rw [he]
  refine (add_le_add sc (mul_le_mul_of_nonneg_left hd (norm_nonneg u))).trans_eq ?_
  unfold guarantee
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * (T:ℝ))]
  ring

end BanditRL.OnlineKTRate
