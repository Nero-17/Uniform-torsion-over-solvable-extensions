import Q473Plus.Effect.GenerateCanonicalTable
import Q473Plus.Effect.ProjectorCover
import Q473Plus.Effect.AffineFiniteGenerators
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Atlas LineProjector
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] [CharZero K]
  [Encodable K] (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π]
  {V : X.Opens} [Nonempty V]

set_option maxHeartbeats 1800000 in
theorem principal_charts (av : IsAffineOpen V) (n : ℕ) :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    let m := finrank X.functionField (KaehlerDifferential K X.functionField)
    ∀ (x : Fin n → Γ(X,V)) (_full : Algebra.adjoin K (Set.range x) = ⊤)
      (eqs : List (Formula K (Fin n))), relations x eqs →
      ∃ (J : Type) (_ : Finite J) (U : J → X.Opens) (_ : ∀ j, Nonempty (U j))
        (A : J → CrossChart K X.functionField m), iSup U = V ∧
        (∀ j, IsAffineOpen (U j)) ∧
        (∀ j, letI := (baseRing π (U j)).toAlgebra
              (A j).regularFrame Γ(X,U j)) ∧
        ∃ y : ∀ j, Fin (A j).n → Γ(X,V),
          (∀ j, Algebra.adjoin K (Set.range (y j)) = ⊤) ∧
          ∀ j, (A j).x = algebraMap Γ(X,V) X.functionField ∘ y j := by
  classical
  let _ := baseField π
  let _ := (baseRing π V).toAlgebra
  have : IsScalarTower K Γ(X,V) X.functionField := affine_base_tower π
  have : IsFractionRing Γ(X,V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X _ av
  have : Algebra.Smooth K Γ(X,V) := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,V)))) := by
      rw [← rechart_base av (RingEquiv.refl _) π (fun _ => rfl)]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  intro m x full eqs rel
  let P := minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m)
  obtain ⟨d,_,hd⟩ := function_field_dimension π
  have dim : Algebra.trdeg K X.functionField = m :=
    hd.trans (congrArg _ (differential_rank_of_trdeg hd))
  have proj : LineProjector P := (canonicalSearchOfTrdeg m dim x full eqs rel).property.1
  obtain ⟨cov,aff⟩ := projector_cover av P proj
  let U := fun i : surviving P => X.basicOpen (P i i)
  have ne : ∀ i, Nonempty (U i) := fun i => (aff i).1
  refine ⟨surviving P,inferInstance,U,ne,equationCrossChart X.functionField m x full eqs rel,
    cov,fun i => (aff i).2,?_,fun _ => x,fun _ => full,fun _ => rfl⟩
  intro j
  exact affine_regular π av (aff j).2 n m x full eqs rel j le_rfl
end Q473Plus.Effect.Payload
