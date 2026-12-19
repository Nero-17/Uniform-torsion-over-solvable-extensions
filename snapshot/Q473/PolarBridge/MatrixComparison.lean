import Q473.PolarBridge.GeometricMatrix
import Q473.PolarBridge.FineClassification
import Q473.PolarBridge.UnitaryOrbit
import Q473.PolarBridge.FourRed

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K] {X : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} [StarRing ↥(geometricEndRing X)]
    {T M V : Type} [AddCommGroup T] [AddCommGroup M] [AddCommGroup V]
    [Module ↥(fixedEndRing X F) T] [Module ↥(geometricEndRing X) T]
    {N : ℕ} {Y : Type*}
    {ρ : ↥(fixedEndRing X F) →+* Matrix (Fin N) (Fin N) ℝ}
    {pair : FourMatrix ↥(fixedEndRing X F) → LevelFour T → LevelFour T → V}
    (D : FineClassification Y ρ pair)
    (A : ActualTorsion X F T)
    (hA : ∀ (a : ↥(geometricEndRing X)) (x : T), A.emb (a • x) = a.val (A.emb x))
    (hstar : ∀ (τ : ↥F.fixingSubgroup) r,
      conjEntry X (fixingElement F τ) (star r) = star (conjEntry X (fixingElement F τ) r))
    (betti : ↥(geometricEndRing X) →+* Module.End ℤ M)
    (faithful : Function.Injective betti)
    (red : M →+ T)
    (hred : ∀ a x, red (betti a x) = a • red x)

namespace FineClassification

/-- A single faithful realization of geometric endomorphisms suffices.
All polarized isomorphisms are now concrete units. -/
def validData :
    ValidData Y (T × T) V (LevelFour M) ↥F.fixingSubgroup ρ pair
      ((red.prodMap red).prodMap (red.prodMap red)) A.σ where
  points := D.marked
  Iso H J := PolarIso H.val J.val
  hom _ _ f := unitAction (Betti.fourAction betti) f.val
  faithful := by
    intro H J f g h
    apply Subtype.ext
    exact unitAction_injective _ (Betti.fourAction_injective betti faithful) h
  torsion _ _ f := torsionOperator f.val.val
  comparison _ _ f x := Betti.fourAction_red betti red hred f.val.val x
  classify := D.classify
  conjugate _ _ τ f := PolarIso.twist τ (hstar τ) f
  conjugation := by
    intro H J τ f x
    exact (Betti.fourAction_red betti red hred
      (conjFour X (fixingElement F τ) f.val.val) x).trans
        (A.torsion_conjugation hA τ f.val.val _)
  automorphisms := by
    intro H J f g
    exact unitary_orbit (Betti.fourAction betti) f.val g.val f.property g.property
      (D.finite J.val (D.criterion J.val J.property))

/-- In both directions the matrix of the conjugate is obtained by
conjugating the entries of the same unit. -/
def matrices :
    GeometricMatrices (D.validData A hA hstar betti faithful red hred) where
  forward _ _ f := f.val.val
  backward _ _ f := f.val.inv
  right _ _ f := f.val.val_inv
  left _ _ f := f.val.inv_val
  preserves _ _ f := f.property
  equivariant _ _ f τ i j a b x :=
    conjEntry_apply X (fixingElement F τ) (f.val.val i j a b) x
  equivariant_inv _ _ f τ i j a b x :=
    conjEntry_apply X (fixingElement F τ) (f.val.inv i j a b) x

end FineClassification
end Q473.PolarBridge
end
