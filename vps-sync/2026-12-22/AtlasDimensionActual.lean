import AtlasDimensionComplex
import Q473Plus.Effect.DimensionAtlasCheck
import Q473Plus.Effect.AllChartGenerates

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas Order
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

theorem markedPair_of_ring_dimension {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    {b : ℕ} (r : Fin b → A) (span : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (E : List (Formula ℂ (Fin b))) (rel : relations r E) (pos : 0 < ringKrullDim A) :
    ∃ x y : Fin b → ℂ, (∀ p ∈ E, chartExpression x p = 0) ∧
      (∀ p ∈ E, chartExpression y p = 0) ∧ ∃ i, x i ≠ y i := by
  let f := (MvPolynomial.aeval (R := ℂ) r).toRingHom
  have onto : Function.Surjective f := by
    rw [Algebra.adjoin_range_eq_range_aeval] at span
    intro a
    have h : a ∈ (MvPolynomial.aeval (R := ℂ) r).range := by rw [span]; trivial
    exact h
  have hk : (PrimeSpectrum.comap f ⊥).asIdeal = equationIdeal E := rel
  apply Atlas.Query.atlas_complex_two_points E
  · rw [← hk]
    exact (PrimeSpectrum.comap f ⊥).isPrime
  intro hm
  unfold ringKrullDim at pos
  obtain ⟨p,q,hpq⟩ := Order.krullDim_pos_iff.mp pos
  have same (s : PrimeSpectrum A) : equationIdeal E = (PrimeSpectrum.comap f s).asIdeal := by
    apply hm.eq_of_le (PrimeSpectrum.comap f s).isPrime.ne_top
    rw [← hk]
    intro a ha
    exact (show (⊥ : PrimeSpectrum A).asIdeal ≤ s.asIdeal from bot_le) ha
  apply hpq.ne
  apply PrimeSpectrum.ext
  ext a
  obtain ⟨u,rfl⟩ := onto a
  change u ∈ (PrimeSpectrum.comap f p).asIdeal ↔ u ∈ (PrimeSpectrum.comap f q).asIdeal
  rw [← same p, ← same q]

theorem markedPair_of_positive {X : Scheme.{0}} [IsIntegral X] {b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [LocallyOfFiniteType π] [IsClosedImmersion (prod.lift π g)]
    (j : live g) (E : List (Formula ℂ (Fin b)))
    (rel : letI := (baseRing π (projectiveOpen g j)).toAlgebra
           relations (fun l => allRatio g l j) E)
    (pos : 0 < topologicalKrullDim X) :
    ∃ x y : Fin b → ℂ, (∀ p ∈ E, chartExpression x p = 0) ∧
      (∀ p ∈ E, chartExpression y p = 0) ∧ ∃ i, x i ≠ y i := by
  let U := projectiveOpen g j
  haveI : Nonempty U := j.property
  letI := (baseRing π U).toAlgebra
  have au : IsAffineOpen U := projective_affine g π j
  have span : Algebra.adjoin ℂ (Set.range (fun l => allRatio g l j)) = ⊤ :=
    all_chart_generates π g (Equiv.refl _) j.val
  apply markedPair_of_ring_dimension _ span E rel
  let _ := baseField π
  obtain ⟨n,dx,tx⟩ := function_field_dimension π
  obtain ⟨m,du,tu⟩ := affine_open_dimension π U au
  have eq : m = n := Nat.cast_injective (tu.symm.trans tx)
  have hu : topologicalKrullDim U = ringKrullDim Γ(X,U) :=
    (IsHomeomorph.topologicalKrullDim_eq _ au.isoSpec.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X,U))
  rw [← hu,du,eq,← dx]
  exact pos

#print axioms markedPair_of_positive
end Q473Plus.Effect.Payload
