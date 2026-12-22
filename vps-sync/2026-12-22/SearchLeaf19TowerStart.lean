import SearchLeaf19Start

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19
variable {I : Type} [DecidableEq I] [Encodable I] (J : I → Type)
    [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)] [∀ i, Finite (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (c : ℕ → F 0) (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem towerInitialZero (zero : cs 0 = scalarValue c) (x : I × Fin D)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (J x.1) (F 0) ⧸
      Ideal.span {q | q ∈ (E x.1).map (decodeEquation c)})) :
    tableZero J D F cs f N x (0,(inputChoice J E D x).2) := by
  let pred := fun v : ℕ → F 0 =>
    tableZero J D (fun _ => F 0) (fun _ => v) (fun _ => RingHom.id (F 0))
      (fun _ => 0) x (0,(inputChoice J E D x).2)
  exact (congrArg pred zero).mpr (initialAffineZero J E D c x dim)

theorem wideTowerInitialZero (zero : cs 0 = scalarValue c) (x : I × Fin D)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (J x.1) (F 0) ⧸
      Ideal.span {q | q ∈ (E x.1).map (decodeEquation c)})) :
    wideTableZero J D F cs f N (.inl x) (0,(inputChoice J E D x).2) :=
  towerInitialZero J E D F c cs f N zero x dim

#print axioms towerInitialZero
#print axioms wideTowerInitialZero
end Q473Plus.Effect.FiniteProof.Leaf19
