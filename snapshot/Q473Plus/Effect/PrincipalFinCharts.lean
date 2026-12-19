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
theorem principal_fin_charts (av : IsAffineOpen V) (n : ℕ) :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    let m := finrank X.functionField (KaehlerDifferential K X.functionField)
    ∀ (x : Fin n → Γ(X,V)) (_full : Algebra.adjoin K (Set.range x) = ⊤)
      (eqs : List (Formula K (Fin n))), relations x eqs →
      ∃ (r : ℕ) (s : Fin r → Γ(X,V)) (_ : ∀ j, Nonempty (X.basicOpen (s j)))
        (A : Fin r → CrossChart K X.functionField m), (⨆ j, X.basicOpen (s j)) = V ∧
        (∀ j, letI := (baseRing π (X.basicOpen (s j))).toAlgebra
              (A j).regularFrame Γ(X,X.basicOpen (s j))) ∧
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
  let r := Fintype.card (surviving P)
  let e : Fin r ≃ surviving P := (Fintype.equivFin _).symm
  let s := fun j => P (e j) (e j)
  have ne : ∀ j, Nonempty (X.basicOpen (s j)) := fun j => (aff (e j)).1
  refine ⟨r,s,ne,fun j => equationCrossChart X.functionField m x full eqs rel (e j),
    ?_,?_,fun _ => x,fun _ => full,fun _ => rfl⟩
  · exact (e.iSup_comp (g := fun i : surviving P => X.basicOpen (P i i))).trans cov
  · intro j
    exact affine_regular π av (aff (e j)).2 n m x full eqs rel (e j) le_rfl
end Q473Plus.Effect.Payload
