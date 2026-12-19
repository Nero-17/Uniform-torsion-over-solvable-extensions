import Q473Plus.Effect.EquationRegular
import Q473Plus.Effect.AffineTransitions
import Q473Plus.Effect.GenericLift
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas LineProjector
variable {K : Type} [Field K] [Encodable K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) {V W : X.Opens} [Nonempty V] [Nonempty W]

omit [Encodable K] [IsIntegral X] [Nonempty V] [Nonempty W] in
theorem restrict_unit (a : Γ(X,V)) (g : W ≤ X.basicOpen a) :
    IsUnit (X.presheaf.map (homOfLE (g.trans (X.basicOpen_le a))).op a) := by
  have h := (X.toRingedSpace.isUnit_res_basicOpen a).map
    (X.presheaf.map (homOfLE g).op).hom
  change IsUnit (X.presheaf.map (homOfLE g).op
    (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a)) at h
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp] at h
  exact h

theorem affine_regular (av : IsAffineOpen V) (aw : IsAffineOpen W) (n m : ℕ) :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π W).toAlgebra
    letI : IsScalarTower K Γ(X,V) X.functionField := affine_base_tower π
    letI : IsFractionRing Γ(X,V) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X _ av
    ∀ [DecidableEq Γ(X,V)] [Algebra.Smooth K Γ(X,V)]
      (x : Fin n → Γ(X,V)) (full : Algebra.adjoin K (Set.range x) = ⊤)
      (eqs : List (Formula K (Fin n))) (rel : relations x eqs)
      (i : surviving (minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m))),
      W ≤ X.basicOpen (minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m) i i) →
      (equationCrossChart X.functionField m x full eqs rel i).regularFrame Γ(X,W) := by
  let _ := baseField π
  let _ := (baseRing π V).toAlgebra
  let _ := (baseRing π W).toAlgebra
  have : IsScalarTower K Γ(X,V) X.functionField := affine_base_tower π
  have : IsFractionRing Γ(X,V) X.functionField := functionField_isFractionRing_of_isAffineOpen X _ av
  have : IsFractionRing Γ(X,W) X.functionField := functionField_isFractionRing_of_isAffineOpen X _ aw
  intro dec sm x full eqs rel i g
  let a := minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m) i i
  let h := g.trans (X.basicOpen_le a)
  obtain ⟨_,_,_,_⟩ := affine_etale_restriction π av aw h
  apply equation_regular
  have eq : algebraMap Γ(X,V) Γ(X,W) a = X.presheaf.map (homOfLE h).op a := by
    apply IsFractionRing.injective Γ(X,W) X.functionField
    rw [← IsScalarTower.algebraMap_apply]
    exact (generic_res h a).symm
  exact eq.symm ▸ restrict_unit a g
end Q473Plus.Effect.Payload
