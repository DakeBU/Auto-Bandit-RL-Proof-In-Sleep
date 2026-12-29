import BanditRLProof.OnlineKTWitnessRoots

/-!
Check 512 projected updates by kernel reduction. The induction relates every computed
box to the real trajectory, including the original cumulative comparator regret.
-/

namespace BanditRL.OnlineKT.ScalarWitness

structure Enclosure where
  v : Box
  a : Box
  b : Box
  r : Box

def Enclosure.Contains (i : Enclosure) (p : State) : Prop :=
  i.v.Has p.v ∧ i.a.Has p.a ∧ i.b.Has p.b ∧ i.r.Has p.r

def advance (t : ℕ) (k l : ℤ) (p : Enclosure) : Enclosure :=
  let z := ((p.a.div t).neg).mul ((Box.point 1).add p.b.neg)
  let f := gradBox t k
  let s := f.mul p.v
  ⟨(p.v.add ((rootBox l).mul f).neg).clip,
   p.a.add s, p.b.add (s.mul z), p.r.add ((f.mul (z.mul p.v)).add (f.mul (Box.point 100)).neg)⟩

theorem has_step {t : ℕ} {k l : ℤ} {i : Enclosure} {p : State} (ht : 0 < t)
    (hg : validRoot t (t+1) k) (he : validRoot 1 (2*t) l)
    (h : i.Contains p) : (advance t k l i).Contains (step t p) := by
  obtain ⟨hv,ha,hb,hr⟩ := h
  have f := grad_has hg
  have e := eta_has ht he
  have s := f.mul hv
  have h1 : (Box.point 1).Has 1 := by simpa using Box.has_point 1
  have h100 : (Box.point 100).Has 100 := by simpa using Box.has_point 100
  have z := (ha.div t ht).neg.mul (h1.add hb.neg)
  exact ⟨(hv.add (e.mul f).neg).clip, ha.add s, hb.add (s.mul z),
    hr.add ((f.mul (z.mul hv)).add (f.mul h100).neg)⟩

def start : Enclosure := ⟨Box.point 0, Box.point 0, Box.point 0, Box.point 0⟩
theorem first : start.Contains (run 0) := by
  have h : (Box.point 0).Has 0 := by simpa using Box.has_point 0
  exact ⟨h,h,h,h⟩

/-- An integer square root supplies a candidate for a checked interval. -/
def guess (a b : ℕ) : ℤ := (Q.toNat * Q.toNat * a / b).sqrt

def enclose : ℕ → Enclosure
  | 0 => start
  | n+1 => advance (n+1) (guess (n+1) (n+2)) (guess 1 (2*(n+1))) (enclose n)

def rootsOk : ℕ → Bool
  | 0 => true
  | n+1 => rootsOk n && validRoot (n+1) (n+2) (guess (n+1) (n+2)) &&
    validRoot 1 (2*(n+1)) (guess 1 (2*(n+1)))

theorem covers (n : ℕ) (h : rootsOk n) : (enclose n).Contains (run n) := by
  induction n with
  | zero => exact first
  | succ n ih =>
    rw [rootsOk, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [enclose,run]
    exact has_step (Nat.succ_pos n) h.1.2 h.2 (ih h.1.1)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 25000 in
theorem violation :
  (∀ t : ℕ, 1 ≤ t → t ≤ 512 → |g t| ≤ 1) ∧
  100 * (Real.sqrt (Real.log (Real.exp 1 * 100 * 512 + 1)) + 1) * Real.sqrt (2 * 512) + 1 <
    (run 512).r := by
  have h : rootsOk 512 = true ∧ Q * 15005 < (enclose 512).r.l := by decide +kernel
  have c := covers 512 h.1
  have hl := h.2
  have h' : (Q:ℝ) * 15005 < (enclose 512).r.l := by exact_mod_cast hl
  have b := (mul_lt_mul_iff_right₀ Qpos).mp (h'.trans_le c.2.2.2.1)
  exact ⟨fun t _ _ => gradients t, printed_upper.trans (lt_trans (by norm_num) b)⟩

end BanditRL.OnlineKT.ScalarWitness
