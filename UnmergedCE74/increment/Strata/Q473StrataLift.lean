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

theorem read21_success_iff (x : WidthKey I D) (a : wideTables J x)
    (y : ℕ × wideNode J D) :
    (∃ k, read21 J F cs f N e z P rep ⟨x,a⟩ k = some y) ↔
    ∃ u : Code21 (bSize x) (pSize J e x), out21 J e x a u = y ∧
      ∀ q ∈ tests21 J F cs f N e x a u,
        holds id q (Empty.elim : Empty → AlgebraicClosure (F a.1)) := by
  constructor
  · rintro ⟨k,h⟩
    unfold read21 at h
    obtain ⟨u,_,hu⟩ := Option.bind_eq_some_iff.mp h
    split at hu
    · rename_i yes
      refine ⟨u, Option.some.inj hu, ?_⟩
      intro q hq
      exact (fieldDecision_correct decideAtlas (z a.1) (P a.1) (rep a.1)
        decideAtlas_correct q).mp (List.all_eq_true.mp yes q hq)
    · contradiction
  · rintro ⟨u,rfl,valid⟩
    exact ⟨Encodable.encode u, read21_complete J F cs f N e z P rep x a u valid⟩

#print axioms read21_success_iff
end Q473Plus.Effect.FiniteProof.Lift19
