import Q473StrataRootTablesNative108
import Q473StrataCoeffSquareNative109
import Q473StrataGraphRenameNative109
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily Lift19 Payload.GeometricFamily.Ranked
open MvPolynomial

theorem regularTablesNative109 {α : Type} (occ : α → ℕ → Prop) (a : α) (d : ℕ) (b : α)
    {B X K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [DecidableEq B] [DecidableEq X] [Encodable (X → K)] (e : ℕ ≃ (Fin 1 → K))
    (c c' : ℕ → K) (p q : List (EquationCode (B ⊕ X)))
    (p' q' : List (EquationCode ((B ⊕ Fin 1) ⊕ X)))
    (src : occ a = tableOcc c p q) (dst : occ b = tableOcc c' p' q')
    (P : Polynomial (MvPolynomial B K)) (hp : P.Monic) (hd : P.natDegree ≤ d)
    (z : MvPolynomial (B ⊕ X) K)
    (hz : P.eval₂ (rename (Sum.inl : B → B ⊕ X) (R := K)).toRingHom z ∈
      p.map (decodeEquation c))
    (he : p'.map (decodeEquation c') =
      (MvPolynomial.X (Sum.inl (Sum.inr 0)) -
        rename (Sum.map Sum.inl id : B ⊕ X → (B ⊕ Fin 1) ⊕ X) z) ::
      (p.map (decodeEquation c)).map (fun g => rename (Sum.map Sum.inl id) g))
    (hn : q'.map (decodeEquation c') =
      (q.map (decodeEquation c)).map (fun g => rename (Sum.map Sum.inl id) g)) :
    Branches19Tables occ a d b ∧ ∀ m, occ a m → sampleCheck occ m (.branches d b) := by
  refine rootTablesNative108 (Ω := Ω) occ a d b e c c' p q p' q' src dst
    (Equiv.refl _) (Equiv.refl _) (fun u => P.map (aeval u).toRingHom)
    (fun u x => aeval (Sum.elim u x) z) (fun _ => hp.map _)
    (fun _ => Polynomial.natDegree_map_le.trans hd) ?_ ?_
  · intro u x hx
    exact rootOnSourceNative109 u x P z (hx.1 _ hz)
  · intro u x hx
    rw [he, hn]
    exact graphRenameNative109 u x z _ _ hx

end Q473Plus.Effect.FiniteProof
