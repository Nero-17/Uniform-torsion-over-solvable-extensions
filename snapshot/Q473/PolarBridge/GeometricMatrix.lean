import Q473.PolarBridge.MatrixDescent
import Q473.PolarBridge.ValidData

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Matrix

variable {K : Type} [Field K] {X : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)}
    [StarRing ↥(fixedEndRing X F)] [StarRing ↥(geometricEndRing X)]
    {Y : Type*} {G V M : Type} [AddCommGroup G] [AddCommGroup V] [AddCommGroup M]
    {N : ℕ} {ρ : ↥(fixedEndRing X F) →+* Matrix (Fin N) (Fin N) ℝ}
    {pair : FourMatrix ↥(fixedEndRing X F) → G × G → G × G → V}
    {red : M →+ G × G} {σ : ↥F.fixingSubgroup → G ≃+ G}

/-- Coordinates of an isomorphism of the two polarized fourth powers
over the algebraic closure. Each block is a geometric endomorphism.
No field of definition is imposed on the matrices. -/
structure GeometricMatrices
    (D : ValidData Y G V M ↥F.fixingSubgroup ρ pair red σ) where
  forward : ∀ H J, D.Iso H J → FourMatrix ↥(geometricEndRing X)
  backward : ∀ H J, D.Iso H J → FourMatrix ↥(geometricEndRing X)
  right : ∀ H J f, forward H J f * backward H J f = 1
  left : ∀ H J f, backward H J f * forward H J f = 1
  preserves : ∀ H J f, star (forward H J f) * fieldMatrixMap X F J.val *
    forward H J f = fieldMatrixMap X F H.val
  equivariant : ∀ H J f (τ : ↥F.fixingSubgroup) i j a b (x : X.Points),
    (forward H J (D.conjugate H J τ f) i j a b).val
        ((show Field.absoluteGaloisGroup K from τ.val) • x) =
      (show Field.absoluteGaloisGroup K from τ.val) • (forward H J f i j a b).val x
  equivariant_inv : ∀ H J f (τ : ↥F.fixingSubgroup) i j a b (x : X.Points),
    (backward H J (D.conjugate H J τ f) i j a b).val
        ((show Field.absoluteGaloisGroup K from τ.val) • x) =
      (show Field.absoluteGaloisGroup K from τ.val) • (backward H J f i j a b).val x

theorem GeometricMatrices.descend
    {D : ValidData Y G V M ↥F.fixingSubgroup ρ pair red σ}
    (C : GeometricMatrices D)
    (hstar : ∀ x, includeMap X F (star x) = star (includeMap X F x))
    (H J : ValidForm ρ) (f : D.Iso H J)
    (fixed : ∀ τ, D.conjugate H J τ f = f) :
    ∃ P Q : FourMatrix ↥(fixedEndRing X F),
      P * Q = 1 ∧ Q * P = 1 ∧ star P * J.val * P = H.val := by
  refine descend_four_matrices X F hstar H.val J.val (C.forward H J f) (C.backward H J f)
    ?_ ?_ (C.right H J f) (C.left H J f) (C.preserves H J f)
  · intro τ i j a b x
    simpa only [fixed τ] using C.equivariant H J f τ i j a b x
  · intro τ i j a b x
    simpa only [fixed τ] using C.equivariant_inv H J f τ i j a b x

end Q473.PolarBridge
end
