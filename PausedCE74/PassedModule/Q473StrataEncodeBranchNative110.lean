import Q473StrataRegularTablesNative109
import Q473StrataCodeListsNative110
import Q473StrataSourceIdealNative110

namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily Lift19
open MvPolynomial

theorem encodeBranchNative110 {B X K Ω : Type} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [DecidableEq B] [DecidableEq X] [Encodable (X → K)] (e : ℕ ≃ (Fin 1 → K))
    (c : ℕ → K) (hc : Function.Surjective c) (p q : List (EquationCode (B ⊕ X)))
    (P : Polynomial (MvPolynomial B K)) (hp : P.Monic) (d : ℕ) (hd : P.natDegree ≤ d)
    (z : MvPolynomial (B ⊕ X) K)
    (hz : P.eval₂ (rename (Sum.inl : B → B ⊕ X) (R := K)).toRingHom z ∈
      Ideal.span {g | g ∈ p.map (decodeEquation c)}) :
    ∃ p' q' : List (EquationCode ((B ⊕ Fin 1) ⊕ X)),
      ∀ {α : Type} (occ : α → ℕ → Prop) (a b : α),
        occ a = tableOcc c p q → occ b = tableOcc c p' q' →
        Branches19Tables occ a d b ∧ ∀ m, occ a m → sampleCheck occ m (.branches d b) := by
  let f := P.eval₂ (rename (Sum.inl : B → B ⊕ X) (R := K)).toRingHom z
  obtain ⟨s, hs⟩ := encodeEquation c hc f
  have hsrc : tableOcc c (s :: p) q = tableOcc c p q := by
    funext m
    unfold tableOcc
    simp only [List.map_cons, hs, sourceIdealNative110 _ _ f hz]
  let ρ : B ⊕ X → (B ⊕ Fin 1) ⊕ X := Sum.map Sum.inl id
  obtain ⟨p', q', he, hn⟩ := codeTwoListsNative110 c hc
    ((MvPolynomial.X (Sum.inl (Sum.inr 0)) - rename ρ z) ::
      ((s :: p).map (decodeEquation c)).map (fun g => rename ρ g))
    ((q.map (decodeEquation c)).map (fun g => rename ρ g))
  refine ⟨p', q', ?_⟩
  intro α occ a b src dst
  refine regularTablesNative109 (Ω := Ω) occ a d b e c c (s :: p) q p' q'
    (src.trans hsrc.symm) dst P hp hd z ?_ he hn
  rw [List.map_cons, hs]
  exact List.mem_cons.mpr (Or.inl rfl)

end Q473Plus.Effect.FiniteProof
