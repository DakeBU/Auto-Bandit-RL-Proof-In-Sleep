import Mathlib

/-!
Closed integer enclosures for the one-dimensional example in Orabona v10, Section 13.4.
Both endpoints have denominator Q. Negative products and divisions round outward.
-/

namespace BanditRL.OnlineKT.ScalarWitness

noncomputable section

def g (t : ℕ) : ℝ :=
  if 354 < t then -1 else
  if t ≤ 2 ∨ t % 2 = 0 then 1 else -Real.sqrt ((t : ℝ) / (t + 1 : ℝ))

structure State where
  v : ℝ
  a : ℝ
  b : ℝ
  r : ℝ

def step (t : ℕ) (p : State) : State :=
  let z := -(p.a / t) * (1 - p.b)
  let s := g t * p.v
  ⟨max (-1) (min 1 (p.v - Real.sqrt 2 / (2 * Real.sqrt t) * g t)),
   p.a + s, p.b + s * z, p.r + (g t * (z * p.v) - g t * 100)⟩

def run : ℕ → State
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 => step (n + 1) (run n)

end

def Q : ℤ := 100000000000000000000000000000000
theorem Qpos : (0 : ℝ) < Q := by norm_num [Q]
structure Box where
  l : ℤ
  h : ℤ

namespace Box
def Has (i : Box) (x : ℝ) : Prop := (i.l : ℝ) ≤ Q*x ∧ Q*x ≤ (i.h : ℝ)
def point (n : ℤ) : Box := ⟨Q*n,Q*n⟩
def neg (i : Box) : Box := ⟨-i.h,-i.l⟩
def add (i j : Box) : Box := ⟨i.l+j.l,i.h+j.h⟩
def div (i : Box) (d : ℤ) : Box := ⟨i.l/d,-(-i.h/d)⟩
def mul (i j : Box) : Box :=
  div ⟨min (min (i.l*j.l) (i.l*j.h)) (min (i.h*j.l) (i.h*j.h)),
       max (max (i.l*j.l) (i.l*j.h)) (max (i.h*j.l) (i.h*j.h))⟩ Q
def clip (i : Box) : Box := ⟨max (-Q) (min Q i.l),max (-Q) (min Q i.h)⟩
variable {i j : Box} {x y : ℝ}

theorem has_point (n : ℤ) : (point n).Has n := by simp [Has,point]
theorem Has.neg (a : i.Has x) : i.neg.Has (-x) := by
  simpa [Has,Box.neg] using And.intro a.2 a.1
theorem Has.add (a : i.Has x) (b : j.Has y) : (i.add j).Has (x+y) := by
  simpa [Has,Box.add,mul_add] using And.intro (add_le_add a.1 b.1) (add_le_add a.2 b.2)
theorem Has.clip (a : i.Has x) : i.clip.Has (max (-1) (min 1 x)) := by
  simp only [Has,Box.clip,Int.cast_max,Int.cast_min,Int.cast_neg,
    mul_max_of_nonneg _ _ Qpos.le,mul_min_of_nonneg _ _ Qpos.le,mul_neg,mul_one]
  exact ⟨max_le_max le_rfl (min_le_min le_rfl a.1), max_le_max le_rfl (min_le_min le_rfl a.2)⟩

theorem floor_le (n d : ℤ) (hd : 0 < d) : ((n / d : ℤ) : ℝ) * d ≤ n := by
  exact_mod_cast Int.ediv_mul_le n hd.ne'

theorem shrink {d : ℤ} (hd : 0 < d) {z : ℝ}
    (hl : (i.l : ℝ) ≤ z*d) (hh : z*d ≤ (i.h : ℝ)) :
    ((i.div d).l : ℝ) ≤ z ∧ z ≤ ((i.div d).h : ℝ) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨(mul_le_mul_iff_left₀ hp).mp ((floor_le i.l d hd).trans hl), ?_⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  simp only [Box.div,Int.cast_neg,neg_mul]
  have h := floor_le (-i.h) d hd
  rw [Int.cast_neg] at h
  exact hh.trans (neg_le_neg_iff.mp (by simpa using h))

theorem Has.div (a : i.Has x) (t : ℕ) (ht : 0 < t) :
    (i.div t).Has (x/t) := by
  have hd : (0:ℤ) < t := by exact_mod_cast ht
  apply shrink hd
  · simpa [← mul_div_assoc,div_mul_cancel₀ _ (show (t:ℝ) ≠ 0 by positivity)] using a.1
  · simpa [← mul_div_assoc,div_mul_cancel₀ _ (show (t:ℝ) ≠ 0 by positivity)] using a.2

theorem corners {u v w z p q : ℝ} (a : u ≤ p) (b : p ≤ v) (c : w ≤ q) (d : q ≤ z) :
    min (min (u*w) (u*z)) (min (v*w) (v*z)) ≤ p*q ∧
      p*q ≤ max (max (u*w) (u*z)) (max (v*w) (v*z)) := by
  have aux (r : ℝ) : min (r*w) (r*z) ≤ r*q ∧ r*q ≤ max (r*w) (r*z) := by
    rcases le_total 0 r with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left c h),
        (mul_le_mul_of_nonneg_left d h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left d h),
        (mul_le_mul_of_nonpos_left c h).trans (le_max_left _ _)⟩
  rcases le_total 0 q with h | h
  · exact ⟨(min_le_left _ _).trans ((aux u).1.trans (mul_le_mul_of_nonneg_right a h)),
      (mul_le_mul_of_nonneg_right b h).trans ((aux v).2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((aux v).1.trans (mul_le_mul_of_nonpos_right b h)),
      (mul_le_mul_of_nonpos_right a h).trans ((aux u).2.trans (le_max_left _ _))⟩

theorem Has.mul (a : i.Has x) (b : j.Has y) : (i.mul j).Has (x*y) := by
  have c := corners a.1 a.2 b.1 b.2
  rw [show (Q:ℝ)*x*(Q*y) = Q*(x*y)*Q by ring] at c
  apply shrink (show 0 < Q by decide)
  · simpa only [Int.cast_min,Int.cast_mul] using c.1
  · simpa only [Int.cast_max,Int.cast_mul] using c.2

end Box

end BanditRL.OnlineKT.ScalarWitness
