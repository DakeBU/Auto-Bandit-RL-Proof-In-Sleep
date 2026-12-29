import BanditRLProof.OnlineMirrorProtocol

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorProtocolCanary

theorem empty_step (g : ℕ → ℝ) (x : ℝ) :
    mirrorTrace (fun z => z^2) ∅ x (fun _ => 1) g 1 = none := by
  have h := (mirror_protocol (fun z : ℝ => z^2) ∅ x (fun _ => 1) g).2.2 0 x rfl
  exact h.1.mpr (by rintro ⟨z,hz⟩; exact hz.1)

theorem future_independent (g g' : ℕ → ℝ) (h : g 0 = g' 0) :
    mirrorTrace (fun z => z^2) Set.univ 1 (fun _ => 2) g 1 =
      mirrorTrace (fun z => z^2) Set.univ 1 (fun _ => 2) g' 1 :=
  (mirror_protocol _ _ _ _ _).2.1 1 _ _ (fun _ _ => rfl)
    (fun i hi => by rwa [show i = 0 by omega])

end Tests.OnlineMirrorProtocolCanary
