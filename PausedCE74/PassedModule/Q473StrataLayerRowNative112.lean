import Q473StrataWideRowNative111
import Q473StrataRootEnumNative112
import Q473StrataWidthCoordNative112
import SearchExtend19Tower
import PathScalars40
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)]
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem layerRowNative112 (l : ℕ) [CharZero (F l)] {Ω : Type}
    [Field Ω] [Algebra (F l) Ω] [IsAlgClosure (F l) Ω]
    {x y : WidthKey I D} [DecidableEq (wideNode J D)]
    {m n r s : ℕ} (eB : baseIndex x ≃ Fin m) (eC : baseIndex y ≃ Fin n)
    (eX : pointIndex J x ≃ Fin r) (eY : pointIndex J y ≃ Fin s)
    (hb : n = m + 1) (hr : s = r)
    (d : ℕ) (p q : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (P : Polynomial (MvPolynomial (baseIndex x) (F l))) (hp : P.Monic) (hd : P.natDegree ≤ d)
    (z : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F l))
    (hz : P.eval₂ (MvPolynomial.rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x)
      (R := F l)).toRingHom z ∈ Ideal.span
        {g | g ∈ p.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N l))}) :
    let a : wideNode J D := ⟨x,l,p,q⟩
    ∃ b : wideNode J D, b.1 = y ∧ b.2.1 = l ∧
      Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b ∧
      ∀ rows : List (wideNode J D × ℕ × wideNode J D), ∃ t,
        branches19Check (branchLookup80 (branchCommon83 ((a,d,b)::rows))) a
          (.branches d (.inr b)) t = true := by
  classical
  letI : Fintype (pointIndex J x) := Fintype.ofEquiv (Fin r) eX.symm
  letI : Encodable (pointIndex J x → F l) := Encodable.ofInj
    (fun v => fun i : Fin r => v (eX.symm i)) (by
      intro v w h
      funext i
      simpa using congrFun h (eX i))
  have hc := layerSurj F (PathScalars40.scalars F) f N (PathScalars40.scalars_surjective F) l
  obtain ⟨e⟩ := rootEnumNative112 (F l)
  obtain ⟨⟨base⟩,⟨point⟩⟩ := widthCoordNative112 eB eC eX eY hb hr
  exact wideRowNative111 J F (PathScalars40.scalars F) f N (Ω := Ω) l
    (x := x) (y := y) e d p q base point hc P hp hd z hz
end Q473Plus.Effect.FiniteProof
