import SearchLeaf19Ready
import SearchLeaf19Input

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19 Degree
variable {I K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [DecidableEq I] [Encodable I] (J : I → Type) [∀ i, DecidableEq (J i)]
    [∀ i, Encodable (J i)] [∀ i, Finite (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → K)

set_option maxHeartbeats 650000 in
theorem initialZero (x : I × Fin D)
    (dim : ∀ a : Fin (x.2.val+1) → AlgebraicClosure K, Ring.KrullDimLE 0
      (MvPolynomial (Option (J x.1 × Fin (x.2.val+1))) (AlgebraicClosure K) ⧸
        Ideal.span (fibre_equations (rootEquations ((E x.1).map (decodeEquation c)) (x.2.val+1))
          (separableOpen K (J x.1) (x.2.val+1)) a))) :
    tableZero J D (fun _ => K) (fun _ => scalarValue c) (fun _ => RingHom.id K)
      (fun _ => 0) x (0,(inputChoice J E D x).2) := by
  intro a
  have he := decodeEquationsU (scalarValue c) scalarProduct (scalarNat 1) (scalarSign 1)
    (x.2.val+1) (scalarProduct_ok c) (by simp [scalarNat_ok]) (by simp [scalarSign_ok])
    ((E x.1).map liftEquation)
  have hg := decodeOpenU (ι := J x.1) (scalarValue c) scalarProduct scalarNat scalarSign
    (scalarProduct_ok c) (scalarNat_ok c) (scalarSign_ok c) (x.2.val+1)
  simp only [List.map_map,Function.comp_def,liftEquation_ok] at he
  let pred := fun (L : List (MvPolynomial (Fin (x.2.val+1) ⊕ J x.1 × Fin (x.2.val+1)) K))
      (g : MvPolynomial (Fin (x.2.val+1) ⊕ J x.1 × Fin (x.2.val+1)) K) =>
    Ring.KrullDimLE 0 (MvPolynomial (Option (J x.1 × Fin (x.2.val+1))) (AlgebraicClosure K) ⧸
      Ideal.span (fibre_equations L g a))
  have hg' : ((inputChoice J E D x).2.2.map (decodeEquation (scalarValue c))).prod =
      separableOpen K (J x.1) (x.2.val+1) := by
    exact List.prod_singleton.trans hg
  exact (congrArg₂ pred he hg').mpr (dim a)

#print axioms initialZero
end Q473Plus.Effect.FiniteProof.Leaf19
