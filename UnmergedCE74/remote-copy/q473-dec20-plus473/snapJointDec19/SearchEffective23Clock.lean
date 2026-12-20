import Mathlib.Computability.PartrecCode

namespace Q473Plus.Effect.FiniteProof

open Nat.Partrec.Code

theorem encodedRequestClock {α : Type} [Primcodable α]
    {clock request : α → ℕ} {machine : α → Nat.Partrec.Code}
    (hc : Computable clock) (hm : Computable machine) (hr : Computable request) :
    Computable (fun a => evaln (clock a) (machine a) (request a)) :=
  Nat.Partrec.Code.primrec_evaln.to_comp.comp ((hc.pair hm).pair hr)

theorem encodedRequestStable (machine : Nat.Partrec.Code) (request output : ℕ) :
    output ∈ machine.eval request ↔
      ∃ start : ℕ, ∀ clock ≥ start, output ∈ evaln clock machine request := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp h
    exact ⟨k,fun _ le => Nat.Partrec.Code.evaln_mono le hk⟩
  · rintro ⟨k,hk⟩
    exact Nat.Partrec.Code.evaln_sound (hk k le_rfl)

#print axioms encodedRequestClock
#print axioms encodedRequestStable
end Q473Plus.Effect.FiniteProof
