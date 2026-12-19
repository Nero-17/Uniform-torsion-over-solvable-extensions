import Q473.PolarBridge.MatrixDescent

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K] (X : AbelianVariety K)

/-- Geometric endomorphisms are stable under conjugation on geometric
points, by twisting the structure map on every test scheme. -/
def conjEntry (τ : Field.absoluteGaloisGroup K) :
    ↥(geometricEndRing X) →+* ↥(geometricEndRing X) := by
  let g := endGalois (geometricEndRing X).subtype (fun _ _ h => Subtype.ext h)
    (geometricEndRing_realizes X).stable τ
  have eval (r : ↥(geometricEndRing X)) (x : X.Points) :
      (g r).val (τ • x) = τ • r.val x :=
    endGalois_apply (geometricEndRing X).subtype (fun _ _ h => Subtype.ext h)
      (geometricEndRing_realizes X).stable τ r x
  refine { toFun := g
           map_zero' := map_zero g
           map_add' := map_add g
           map_one' := ?_
           map_mul' := ?_ }
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (g 1).val x = x
    simpa only [smul_inv_smul] using
      (show (g 1).val (τ • (τ⁻¹ • x)) = τ • (τ⁻¹ • x) from eval 1 (τ⁻¹ • x))
  · intro a b
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (g (a * b)).val x = (g a).val ((g b).val x)
    have h (y : X.Points) :
        (g (a * b)).val (τ • y) = (g a).val ((g b).val (τ • y)) := by
      rw [eval, eval, eval]
      rfl
    simpa only [smul_inv_smul] using h (τ⁻¹ • x)

theorem conjEntry_apply (τ : Field.absoluteGaloisGroup K)
    (r : ↥(geometricEndRing X)) (x : X.Points) :
    (conjEntry X τ r).val (τ • x) = τ • r.val x :=
  endGalois_apply (geometricEndRing X).subtype (fun _ _ h => Subtype.ext h)
    (geometricEndRing_realizes X).stable τ r x

def conjFour (τ : Field.absoluteGaloisGroup K) :
    FourMatrix ↥(geometricEndRing X) →+* FourMatrix ↥(geometricEndRing X) :=
  ((conjEntry X τ).mapMatrix :
    Matrix (Fin 2) (Fin 2) ↥(geometricEndRing X) →+*
      Matrix (Fin 2) (Fin 2) ↥(geometricEndRing X)).mapMatrix

variable (F : IntermediateField K (AlgebraicClosure K))

def fixingElement (τ : ↥F.fixingSubgroup) : Field.absoluteGaloisGroup K := τ.val

theorem conjFour_fixed (τ : ↥F.fixingSubgroup) (H : FourMatrix ↥(fixedEndRing X F)) :
    conjFour X (fixingElement F τ) (fieldMatrixMap X F H) = fieldMatrixMap X F H := by
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro a b
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  let s := fixingElement F τ
  have h := (conjEntry_apply X s (includeMap X F (H i j a b)) (s⁻¹ • x)).trans
    ((H i j a b).property.2 τ.val τ.property (s⁻¹ • x)).symm
  change (conjEntry X s (includeMap X F (H i j a b))).val x = (H i j a b).val x
  change (conjEntry X s (includeMap X F (H i j a b))).val (s • (s⁻¹ • x)) =
    (H i j a b).val (s • (s⁻¹ • x)) at h
  simpa only [smul_inv_smul] using h

variable [StarRing ↥(geometricEndRing X)]

theorem conjFour_star (τ : Field.absoluteGaloisGroup K)
    (compat : ∀ r, conjEntry X τ (star r) = star (conjEntry X τ r))
    (P : FourMatrix ↥(geometricEndRing X)) :
    conjFour X τ (star P) = star (conjFour X τ P) := by
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro a b
  exact compat (P j i b a)

end Q473.PolarBridge
end
