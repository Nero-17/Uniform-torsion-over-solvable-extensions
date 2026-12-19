import Q473.ModelBridge.Actual
import Q473.PolarBridge.Geometry

/-! Entrywise descent of polarized geometric isomorphisms to the
endomorphisms fixed over an intermediate field. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K] (X : AbelianVariety K)
  (F : IntermediateField K (AlgebraicClosure K))

/-- Forget the commutation condition, retaining geometricity. -/
def includeMap : ↥(fixedEndRing X F) →+* ↥(geometricEndRing X) where
  toFun x := ⟨x.val, x.property.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def fieldMatrixMap :
    FourMatrix ↥(fixedEndRing X F) →+* FourMatrix ↥(geometricEndRing X) :=
  ((includeMap X F).mapMatrix :
    Matrix (Fin 2) (Fin 2) ↥(fixedEndRing X F) →+*
      Matrix (Fin 2) (Fin 2) ↥(geometricEndRing X)).mapMatrix

theorem fieldMatrixMap_injective : Function.Injective (fieldMatrixMap X F) := by
  intro P Q h
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro a b
  apply Subtype.ext
  exact congrArg (fun M : FourMatrix ↥(geometricEndRing X) => (M i j a b).val) h

/-- A geometric matrix lifts to the fixed ring exactly when its entries
commute with every element of the fixing subgroup. -/
theorem fieldMatrixMap_range (P : FourMatrix ↥(geometricEndRing X)) :
    (∃ p, fieldMatrixMap X F p = P) ↔
      ∀ τ : ↥F.fixingSubgroup, ∀ i j a b, ∀ x : X.Points,
        (P i j a b).val ((show Field.absoluteGaloisGroup K from τ.val) • x) =
          (show Field.absoluteGaloisGroup K from τ.val) • (P i j a b).val x := by
  constructor
  · rintro ⟨p, rfl⟩ τ i j a b x
    exact (p i j a b).property.2 τ.val τ.property x
  · intro h
    let p : FourMatrix ↥(fixedEndRing X F) :=
      Matrix.of fun i j => Matrix.of fun a b =>
        ⟨(P i j a b).val, (P i j a b).property, fun σ hσ => h ⟨σ, hσ⟩ i j a b⟩
    refine ⟨p, ?_⟩
    apply Matrix.ext
    intro i j
    apply Matrix.ext
    intro a b
    rfl

variable [StarRing ↥(geometricEndRing X)] [StarRing ↥(fixedEndRing X F)]

theorem fieldMatrixMap_star (hstar : ∀ x, includeMap X F (star x) = star (includeMap X F x))
    (P : FourMatrix ↥(fixedEndRing X F)) :
    fieldMatrixMap X F (star P) = star (fieldMatrixMap X F P) := by
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro a b
  exact hstar (P j i b a)

/-- Both inverse identities and the polarization equation descend along
the injective map on matrices. -/
theorem descend_four_matrices
    (hstar : ∀ x, includeMap X F (star x) = star (includeMap X F x))
    (H T : FourMatrix ↥(fixedEndRing X F))
    (P Q : FourMatrix ↥(geometricEndRing X))
    (hP : ∀ τ : ↥F.fixingSubgroup, ∀ i j a b, ∀ x : X.Points,
      (P i j a b).val ((show Field.absoluteGaloisGroup K from τ.val) • x) =
        (show Field.absoluteGaloisGroup K from τ.val) • (P i j a b).val x)
    (hQ : ∀ τ : ↥F.fixingSubgroup, ∀ i j a b, ∀ x : X.Points,
      (Q i j a b).val ((show Field.absoluteGaloisGroup K from τ.val) • x) =
        (show Field.absoluteGaloisGroup K from τ.val) • (Q i j a b).val x)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (heq : star P * fieldMatrixMap X F T * P = fieldMatrixMap X F H) :
    ∃ p q : FourMatrix ↥(fixedEndRing X F),
      p * q = 1 ∧ q * p = 1 ∧ star p * T * p = H := by
  obtain ⟨p, hp⟩ := (fieldMatrixMap_range X F P).mpr hP
  obtain ⟨q, hq⟩ := (fieldMatrixMap_range X F Q).mpr hQ
  refine ⟨p, q, fieldMatrixMap_injective X F ?_, fieldMatrixMap_injective X F ?_,
    fieldMatrixMap_injective X F ?_⟩
  · rw [map_mul, map_one, hp, hq, hPQ]
  · rw [map_mul, map_one, hp, hq, hQP]
  · rw [map_mul, map_mul, fieldMatrixMap_star X F hstar, hp, heq]

end Q473.PolarBridge
