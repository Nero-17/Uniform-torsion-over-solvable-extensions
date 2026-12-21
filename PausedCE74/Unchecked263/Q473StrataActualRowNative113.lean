import Q473StrataLayerRowNative112
import SearchRootWideEquiv
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)]
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem actualRowNative113 (l : ℕ) [CharZero (F l)]
    {x : WidthKey I D} [DecidableEq (wideNode J D)]
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (d : ℕ) (p q : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (P : Polynomial (MvPolynomial (baseIndex x) (F l))) (hp : P.Monic) (hd : P.natDegree ≤ d)
    (z : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F l))
    (hz : P.eval₂ (MvPolynomial.rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x)
      (R := F l)).toRingHom z ∈ Ideal.span
        {g | g ∈ p.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N l))}) :
    let a : wideNode J D := ⟨x,l,p,q⟩
    ∃ b : wideNode J D, b.1 = .inr (baseWidth x + 1, pointWidth r x) ∧ b.2.1 = l ∧
      Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b ∧
      (∀ m, wideOccurs J F (PathScalars40.scalars F) f N a m →
        sampleCheck (wideOccurs J F (PathScalars40.scalars F) f N) m (.branches d b)) ∧
      ∀ rows : List (wideNode J D × ℕ × wideNode J D), ∃ t,
        branches19Check (branchLookup80 (branchCommon83 ((a,d,b)::rows))) a
          (.branches d (.inr b)) t = true := by
  let y : WidthKey I D := .inr (baseWidth x + 1, pointWidth r x)
  obtain ⟨b, hb, hl, hw, ht⟩ := layerRowNative112 J F f N l
    (Ω := AlgebraicClosure (F l)) (x := x) (y := y)
    (baseEquiv x) (baseEquiv y) (pointEquiv J e x) (pointEquiv J e y)
    rfl rfl d p q P hp hd z hz
  exact ⟨b, hb, hl, hw, branches19Sample hw, ht⟩
end Q473Plus.Effect.FiniteProof
