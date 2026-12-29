import BanditRLProof.RL.BellmanResidual
open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
noncomputable section
namespace Tests.ResidualCanary

def toy : Model Unit Bool where
  P _ := Kernel.deterministic (fun _ => ()) measurable_const
  prob _ := inferInstance
  r _ x := if x.2 then 1 else 0
  meas _ := measurable_of_countable _
  bounds _ _ := by split <;> simp

def guess (H h : ℕ) (_ : Unit × Bool) : ℝ := ((H-h:ℕ):ℝ)/2

theorem half (H h : ℕ) (hh : h < H) (x : Unit × Bool) :
    |guess H h x - (toy.r h x + ∫ s, envelope (guess H (h+1)) s ∂toy.P h x)| = 1/2 := by
  have e : ((H-h:ℕ):ℝ) = ((H-(h+1):ℕ):ℝ)+1 := by exact_mod_cast (show H-h = H-(h+1)+1 by omega)
  rcases x with ⟨s,a⟩
  cases a <;> simp [guess,envelope,toy,e] <;> ring_nf <;> norm_num

theorem optimal (H n : ℕ) (s : Unit) :
    envelope (bell (reverseData toy H) n) s = n := by
  induction n generalizing s with
  | zero => simp [bell,envelope]
  | succ n ih =>
    have e (a : Bool) : bell (reverseData toy H) (n+1) (s,a) =
        (if a then (1:ℝ) else 0) + n := by
      rw [bell]
      simp only [ih,integral_const,probReal_univ,one_smul]
      rfl
    have u (a : Bool) : bell (reverseData toy H) (n+1) (s,a) ≤ ((n+1:ℕ):ℝ) := by
      rw [e]; cases a <;> simp
      linarith
    have b : BddAbove (Set.range fun a => bell (reverseData toy H) (n+1) (s,a)) :=
      ⟨_,by rintro _ ⟨a,rfl⟩;exact u a⟩
    refine le_antisymm (ciSup_le u) (le_trans ?_ (le_ciSup b true))
    rw [e];simp [add_comm]

theorem zero_return (H n : ℕ) (p : Past Unit Bool) (s : Unit) :
    runV (reverseData toy H) (dated H (fun _ _ => false) (fun _ => measurable_const)) n p s = 0 := by
  induction n generalizing p s with
  | zero => simp [runV,runQ]
  | succ n ih =>
    let π := dated H (fun _ : ℕ => fun _ : Unit => false) (fun _ => measurable_const)
    have e (a : Bool) : runQ (reverseData toy H) π (n+1) p (s,a) =
        if a then (1:ℝ) else 0 := by
      rw [runQ_step]
      unfold π
      simp only [ih,integral_zero,add_zero]
      rfl
    change runV _ π _ _ _ = _
    rw [runV]
    simp only [e]
    simp [π,dated,byState,Kernel.deterministic_apply]

theorem sharp (H : ℕ) (p : Past Unit Bool) :
    (∀ x, guess H H x = 0) ∧
    (∀ h < H, ∀ x, |guess H h x -
      (toy.r h x + ∫ s, envelope (guess H (h+1)) s ∂toy.P h x)| = 1/2) ∧
    (∀ h < H, ∀ s a, guess H h (s,a) ≤ guess H h (s,false)) ∧
    envelope (atStage toy H 0) () -
      runV (reverseData toy H) (dated H (fun _ _ => false) (fun _ => measurable_const)) H p () =
        2*H*(1/2:ℝ) := by
  refine ⟨fun x => by simp [guess],half H,fun _ _ _ _ => le_rfl,?_⟩
  rw [atStage,Nat.sub_zero,optimal,zero_return]
  ring

end Tests.ResidualCanary
