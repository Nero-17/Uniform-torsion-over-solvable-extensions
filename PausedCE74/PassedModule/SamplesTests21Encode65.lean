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

theorem read21_encode_iff65 (x : WidthKey I D) (a : wideTables J x)
    (u : Code21 (bSize x) (pSize J e x))
    : read21 J F cs f N e z P rep ⟨x,a⟩ (Encodable.encode u) = some (out21 J e x a u) ↔
      ∀ q ∈ tests21 J F cs f N e x a u,
        holds id q (Empty.elim : Empty → AlgebraicClosure (F a.1)) := by
  refine ⟨?_, read21_complete J F cs f N e z P rep x a u⟩
  intro accepted q hq
  have yes : (tests21 J F cs f N e x a u).all
      (fieldDecision decideAtlas (z a.1) (P a.1) (rep a.1)) = true := by
    by_contra no
    simp only [read21, Encodable.encodek, Option.bind, if_neg no] at accepted
    cases accepted
  exact (fieldDecision_correct decideAtlas (z a.1) (P a.1) (rep a.1)
    decideAtlas_correct q).mp (List.all_eq_true.mp yes q hq)

#print axioms read21_encode_iff65
end Q473Plus.Effect.FiniteProof.Lift19

