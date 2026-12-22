import SearchLeaf19Initial
import SearchLeaf19Affine
import SearchLeaf19Wide

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19
variable {I K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [DecidableEq I] [Encodable I] (J : I → Type) [∀ i, DecidableEq (J i)]
    [∀ i, Encodable (J i)] [∀ i, Finite (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → K)

theorem initialAffineZero (x : I × Fin D)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (J x.1) K ⧸
      Ideal.span {q | q ∈ (E x.1).map (decodeEquation c)})) :
    tableZero J D (fun _ => K) (fun _ => scalarValue c) (fun _ => RingHom.id K)
      (fun _ => 0) x (0,(inputChoice J E D x).2) :=
  initialZero J E D c x (affine_root_zero _ _ dim)

theorem wideInitialAffineZero (x : I × Fin D)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (J x.1) K ⧸
      Ideal.span {q | q ∈ (E x.1).map (decodeEquation c)})) :
    wideTableZero J D (fun _ => K) (fun _ => scalarValue c) (fun _ => RingHom.id K)
      (fun _ => 0) (.inl x) (0,(inputChoice J E D x).2) :=
  initialAffineZero J E D c x dim

#print axioms initialAffineZero
#print axioms wideInitialAffineZero
end Q473Plus.Effect.FiniteProof.Leaf19
