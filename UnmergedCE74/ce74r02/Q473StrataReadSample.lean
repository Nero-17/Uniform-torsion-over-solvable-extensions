import SearchLift21Complete
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option synthInstance.maxSize 5000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (z t))
open Degree SearchProgramRoot Payload.GeometricFamily
theorem read21_actual_sample [∀ i, DecidableEq (J i)] [DecidableEq (wideNode J D)]
    (x : WidthKey I D) (a : wideTables J x) (u : Code21 (bSize x) (pSize J e x))
    (valid : ∀ q ∈ tests21 J F cs f N e x a u,
      holds id q (Empty.elim : Empty → AlgebraicClosure (F a.1))) :
    branches19Check (read21 J F cs f N e z P rep) (⟨x,a⟩ : wideNode J D)
      (.branches u.2.1 (.inr (out21 J e x a u).2)) (Encodable.encode u) = true ∧
    ∀ m, wideOccurs J F cs f N (⟨x,a⟩ : wideNode J D) m →
      sampleCheck (wideOccurs J F cs f N) m (.branches u.2.1 (out21 J e x a u).2) := by
  have h := read21_complete J F cs f N e z P rep x a u valid
  constructor
  · exact branches19Check_pass (read21 J F cs f N e z P rep) ⟨x,a⟩
      (Encodable.encode u) u.2.1 (out21 J e x a u).2 h
  · exact branches19Sample (read21_sound J F cs f N e z P rep ⟨x,a⟩
      (Encodable.encode u) u.2.1 (out21 J e x a u).2 h)
#print axioms read21_actual_sample
end Q473Plus.Effect.FiniteProof.Lift19
